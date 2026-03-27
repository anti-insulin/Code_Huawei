#include <algorithm>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

using namespace std;
const double EPS = 1e-6;

struct Vector2D {
    double x, y;

    Vector2D(double x = 0, double y = 0) : x(x), y(y) {}
    Vector2D operator-(const Vector2D& other) const { return Vector2D(x - other.x, y - other.y); }
    Vector2D operator+(const Vector2D& other) const { return Vector2D(x + other.x, y + other.y); }
    Vector2D operator*(double scalar) const { return Vector2D(x * scalar, y * scalar); }
    double Dot(const Vector2D& other) const { return x * other.x + y * other.y; }
    double Cross(const Vector2D& other) const { return x * other.y - y * other.x; }
    double Length() const { return std::sqrt(x * x + y * y); }
    Vector2D Normalize() const {
        double len = Length();
        if (len < EPS) {
            return *this;
        }
        return Vector2D(x / len, y / len);
    }
    Vector2D Perp() const { return Vector2D(-y, x); }
};

struct Segment {
    Vector2D p1, p2;
};

struct Polygon {
    std::vector<Vector2D> vertices;

    Polygon() = default;
    Polygon(std::initializer_list<Vector2D> vts) : vertices(vts) {}
    Vector2D GetCenter() const {
        Vector2D center(0, 0);
        if (vertices.empty()) {
            return center;
        }
        for (const auto& v : vertices) {
            center = center + v;
        }
        return center * (1.0 / vertices.size());
    }
    void MoveByVec(const Vector2D& vec) {
        for (auto& v : vertices) {
            v = v + vec;
        }
    }
};

int n1 = 0, n2 = 0, m = 0;
Polygon polygon1;
Polygon polygon2;
vector<Vector2D> testCases;
vector<Segment> valid_NFP_edges; // 存储预处理得到的 NFP 有效外轮廓线段

// ======================== 计算几何基础函数 ========================

double CrossProduct(Vector2D a, Vector2D b, Vector2D c) {
    return (b - a).Cross(c - a);
}

// 判断两条线段是否严格内部相交（不包含端点接触和共线）
bool StrictCross(Vector2D a, Vector2D b, Vector2D c, Vector2D d) {
    double cp1 = CrossProduct(a, b, c);
    double cp2 = CrossProduct(a, b, d);
    double cp3 = CrossProduct(c, d, a);
    double cp4 = CrossProduct(c, d, b);

    if (((cp1 > EPS && cp2 < -EPS) || (cp1 < -EPS && cp2 > EPS)) &&
        ((cp3 > EPS && cp4 < -EPS) || (cp3 < -EPS && cp4 > EPS))) {
        return true;
    }
    return false;
}

// 计算点到线段的最短距离，并返回最近投影点
double DistToSegment(Vector2D p, Vector2D a, Vector2D b, Vector2D& closestPoint) {
    Vector2D ab = b - a;
    double lenSq = ab.Dot(ab);
    if (lenSq < EPS * EPS) {
        closestPoint = a;
        return (p - a).Length();
    }
    double t = (p - a).Dot(ab) / lenSq;
    if (t < 0.0) {
        closestPoint = a;
    } else if (t > 1.0) {
        closestPoint = b;
    } else {
        closestPoint = a + ab * t;
    }
    return (p - closestPoint).Length();
}

// 判断点是否严格在多边形内部（基于射线法，落在边界上返回 false）
bool PointStrictlyInPoly(Vector2D p, const Polygon& poly) {
    int crossings = 0;
    int n = poly.vertices.size();

    // 先判断是否在边界上
    for (int i = 0; i < n; ++i) {
        Vector2D a = poly.vertices[i];
        Vector2D b = poly.vertices[(i + 1) % n];
        Vector2D closest;
        if (DistToSegment(p, a, b, closest) < EPS) {
            return false; // 在边界上不算严格在内部
        }
    }

    // 射线法统计交点数量
    for (int i = 0; i < n; ++i) {
        Vector2D a = poly.vertices[i];
        Vector2D b = poly.vertices[(i + 1) % n];
        if (a.y > b.y) std::swap(a, b);
        
        if (p.y > a.y + EPS && p.y < b.y + EPS) {
            double x_intersect = a.x + (p.y - a.y) * (b.x - a.x) / (b.y - a.y);
            if (x_intersect > p.x) {
                crossings++;
            }
        }
    }
    return (crossings % 2) == 1;
}

// 判断两个多边形是否发生面积重叠 (边界接触不算重叠)
bool IsOverlapping(const Polygon& A, const Polygon& B) {
    int nA = A.vertices.size();
    int nB = B.vertices.size();

    // 1. 判断边与边是否发生严格交叉
    for (int i = 0; i < nA; ++i) {
        Vector2D a1 = A.vertices[i];
        Vector2D a2 = A.vertices[(i + 1) % nA];
        for (int j = 0; j < nB; ++j) {
            Vector2D b1 = B.vertices[j];
            Vector2D b2 = B.vertices[(j + 1) % nB];
            if (StrictCross(a1, a2, b1, b2)) return true;
        }
    }

    // 2. 判断顶点是否严格位于对方多边形内部
    for (int i = 0; i < nA; ++i) {
        if (PointStrictlyInPoly(A.vertices[i], B)) return true;
    }
    for (int i = 0; i < nB; ++i) {
        if (PointStrictlyInPoly(B.vertices[i], A)) return true;
    }

    // 3. 应对极端完美贴合的情况（边中点校验）
    for (int i = 0; i < nA; ++i) {
        Vector2D mid = (A.vertices[i] + A.vertices[(i + 1) % nA]) * 0.5;
        if (PointStrictlyInPoly(mid, B)) return true;
    }

    return false;
}

// 求解两条直线（线段扩展）的交点
bool GetIntersection(Vector2D a, Vector2D b, Vector2D c, Vector2D d, Vector2D& out) {
    double denominator = (a.x - b.x) * (c.y - d.y) - (a.y - b.y) * (c.x - d.x);
    if (std::abs(denominator) < EPS) return false; // 平行或共线

    double t = ((a.x - c.x) * (c.y - d.y) - (a.y - c.y) * (c.x - d.x)) / denominator;
    double u = -((a.x - b.x) * (a.y - c.y) - (a.y - b.y) * (a.x - c.x)) / denominator;

    // 检查交点是否严格在两条线段内
    if (t > -EPS && t < 1.0 + EPS && u > -EPS && u < 1.0 + EPS) {
        out = a + (b - a) * t;
        return true;
    }
    return false;
}

// ======================== 算法核心流程 ========================

// 选手在规定的时间内进行预处理，完成后返回OK
void PreProcess() {
    vector<Segment> potential_edges;
    int nA = polygon1.vertices.size();
    int nB = polygon2.vertices.size();

    // 1. 生成所有滑动轨迹线 (V_A - E_B 以及 V_B - E_A)
    for (int i = 0; i < nA; ++i) {
        Vector2D a = polygon1.vertices[i];
        for (int j = 0; j < nB; ++j) {
            Vector2D b1 = polygon2.vertices[j];
            Vector2D b2 = polygon2.vertices[(j + 1) % nB];
            potential_edges.push_back({a - b1, a - b2});
        }
    }
    
    for (int i = 0; i < nB; ++i) {
        Vector2D b = polygon2.vertices[i];
        for (int j = 0; j < nA; ++j) {
            Vector2D a1 = polygon1.vertices[j];
            Vector2D a2 = polygon1.vertices[(j + 1) % nA];
            potential_edges.push_back({a1 - b, a2 - b});
        }
    }

    // 2. 线段求交与打断
    vector<Segment> splitted;
    for (size_t i = 0; i < potential_edges.size(); ++i) {
        vector<pair<double, Vector2D>> pts;
        Vector2D p1 = potential_edges[i].p1;
        Vector2D p2 = potential_edges[i].p2;
        double len = (p2 - p1).Length();
        if (len < EPS) continue;

        pts.push_back({0.0, p1});
        pts.push_back({len, p2});

        for (size_t j = 0; j < potential_edges.size(); ++j) {
            if (i == j) continue;
            Vector2D inters;
            if (GetIntersection(p1, p2, potential_edges[j].p1, potential_edges[j].p2, inters)) {
                double d = (inters - p1).Length();
                // 确保交点落在当前线段的范围内
                if ((inters - p1).Dot(p2 - p1) >= 0 && d <= len + EPS) {
                    pts.push_back({d, inters});
                }
            }
        }

        // 按距离排序交点
        sort(pts.begin(), pts.end(), [](const pair<double, Vector2D>& a, const pair<double, Vector2D>& b) {
            return a.first < b.first;
        });

        // 沿交点切分形成小线段
        for (size_t k = 0; k < pts.size() - 1; ++k) {
            if (pts[k+1].first - pts[k].first > EPS) {
                splitted.push_back({pts[k].second, pts[k+1].second});
            }
        }
    }

    // 2.5 线段去重 (提升后续重叠校验速度)
    sort(splitted.begin(), splitted.end(), [](const Segment& a, const Segment& b) {
        Vector2D m1 = (a.p1 + a.p2) * 0.5;
        Vector2D m2 = (b.p1 + b.p2) * 0.5;
        if (std::abs(m1.x - m2.x) > EPS) return m1.x < m2.x;
        return m1.y < m2.y - EPS;
    });

    vector<Segment> unique_splitted;
    if (!splitted.empty()) {
        unique_splitted.push_back(splitted[0]);
        for (size_t i = 1; i < splitted.size(); ++i) {
            Vector2D m1 = (splitted[i].p1 + splitted[i].p2) * 0.5;
            Vector2D m2 = (unique_splitted.back().p1 + unique_splitted.back().p2) * 0.5;
            if ((m1 - m2).Length() > EPS) {
                unique_splitted.push_back(splitted[i]);
            }
        }
    }

    // 3. 过滤出真正的 NFP 边界 (中点有效性校验)
    for (const auto& seg : unique_splitted) {
        Vector2D mid = (seg.p1 + seg.p2) * 0.5;
        Polygon B_moved = polygon2;
        B_moved.MoveByVec(mid);
        // 如果将B移到线段中点处没有发生内重叠，说明该线段为合法的NFP边界
        if (!IsOverlapping(polygon1, B_moved)) {
            valid_NFP_edges.push_back(seg);
        }
    }
}

// 计算最小平移距离和向量
Vector2D GenSolution(const Vector2D& vec) {
    Polygon B_moved = polygon2;
    B_moved.MoveByVec(vec);

    // 如果初始状态就不重叠，直接返回 0 向量
    if (!IsOverlapping(polygon1, B_moved)) {
        return {0.0, 0.0};
    }

    double minDistance = std::numeric_limits<double>::infinity();
    Vector2D bestTranslation(0, 0);

    // 遍历所有有效的 NFP 边界段，找出脱离重叠区距离最短的目标点
    for (const auto& seg : valid_NFP_edges) {
        Vector2D closestPt;
        double dist = DistToSegment(vec, seg.p1, seg.p2, closestPt);
        if (dist < minDistance) {
            minDistance = dist;
            bestTranslation = closestPt - vec;
        }
    }

    // 防御性编程：万一未找到（仅在极端异常数据中出现）
    if (minDistance == std::numeric_limits<double>::infinity()) {
        return {0.0, 0.0};
    }

    return bestTranslation;
}

int main() {
    // std::ios::sync_with_stdio(false);
    // std::cin.tie(nullptr);

    // =============== 1. read polygons ===================
    cin >> n1 >> n2;

    if (n1 <= 0 || n2 <= 0) {
        cerr << "Input data error: the number of vertices of both polygons should be greater than 2" << endl;
        return 1;
    }

    polygon1.vertices.resize(n1);
    for (int i = 0; i < n1; ++i) {
        cin >> polygon1.vertices[i].x >> polygon1.vertices[i].y;
    }

    polygon2.vertices.resize(n2);
    for (int i = 0; i < n2; ++i) {
        cin >> polygon2.vertices[i].x >> polygon2.vertices[i].y;
    }


    // wait for OK to ensure all polygon data is received
    string okResp;
    cin >> okResp;
    if (okResp != "OK") {
        cerr << "Input data error: waiting for OK after obtaining polygons but I get " << okResp << endl;
        return 0;
    }

    // ============== 2. preprocess ===================
    PreProcess();
    
    // send OK after finishing preprocessing
    cout << "OK" << endl;
    cout.flush();

    // 注意：线上格式在这里直接读取了测试点数量 m
    cin >> m;
    testCases.resize(m);
    // ============== 3. read test data ===================
    for (int i = 0; i < m; ++i) {
        cin >> testCases[i].x >> testCases[i].y;
    }

    // wait for OK to ensure all test cases are received
    cin >> okResp;
    if (okResp != "OK") {
        cerr << "Input data error: waiting for OK after that I have received all test points but I get " << okResp
             << endl;
        return 0;
    }

    // ================ 4. solve and output results ===================
    // 关键点：线上判题器要求先输出测试点的总数量 m
    std::cout << m << std::endl;
    std::cout.flush();
    
    for (int i = 0; i < m; ++i) {
        const Vector2D& res = GenSolution(testCases[i]);
        cout << fixed << std::setprecision(5) << res.x << " " << res.y << "\n";
    }

    // send OK after outputting all answer
    cout << "OK" << endl;
    cout.flush(); // 一次性强制把结果和 OK 全部推给判题器

    return 0;
}