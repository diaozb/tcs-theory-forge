# 相干量子 MDS 码空间的最低几何价格：线性最优性、跨份可加性与投影界

## 一、核心定理

**结论是肯定的。** 在第 1.1 节列明的普通谱几何、子群高斯切割公式、模谱平面存在性及边界通量等论文结果下，式 (67) 给出整个 MDS 码空间的投影界，式 (78) 给出单份基准的有限计算公式。事实上，投影界适用于素域上的任意嵌套线性码空间，不需要 MDS 假设，也不需要 \(\ell\) 的奇偶性。MDS 假设用于识别所研究的编码空间，并简化各切割上的基准计算。

以下 \(\log=\log_2\)，\(\ln\) 表示自然对数，熵中约定 \(0\log 0=0\)。张量的系数域是 \(\mathbb C\)，标准基正交归一，采用 Hermitian 内积 \(\langle X,Y\rangle_F=\sum_z\overline{X_z}Y_z\) 及其 Frobenius 范数，\(\|\cdot\|_\infty\) 表示最大系数绝对值。码及其投影的维数均在相应有限域上计算。

设 \(m\ge1\) 为整数，\([m]=\{1,\ldots,m\}\)，\(E=\mathbb F_q^m\)，其中 \(q\) 是素数。对 \(z\in E\) 写 \(|z\rangle=\bigotimes_{i=1}^m|z_i\rangle\)。对 \(D\subseteq E\) 记
\[
T_D=\sum_{z\in D}|z\rangle.
\]
给定两个线性子空间 \(A\le B\le E\)，定义复线性码空间
\[
\mathscr Q(A,B)=
\operatorname{span}_{\mathbb C}\{T_{z+A}:z\in B\},
\]
并记其正交投影为 \(\Pi_{A,B}\)。

将第 \(i\) 个字母的张量腿放置在 \(x_i\in\mathbb R^2\)，记
\[
S=\{x_1,\ldots,x_m\},\qquad
\Phi=\mathcal P_2,\qquad
w=\log q.
\]
所有张量幂均按物理点分组，同一点的各条腿允许任意联合复线性操作。特别地，\(n\) 份的格式为
\[
(\mathbb C^E)^{\otimes n}\simeq
\bigotimes_{i=1}^m\mathbb C^{\mathbb F_q^n},
\]
若物理点重合再合并相应因子。对 \(D\subseteq E^n\) 或其他有限字母表乘积中的子集也沿用上述 \(T_D\) 记号。

对任意非空有限点集或非空紧凸集 \(P\subseteq\mathbb R^2\)，定义
\[
W(P)=\sqrt{2\pi}\,\mathbb E_{G\sim N(0,I_2)}
\max_{x\in P}G\cdot x.
\]
记 \(\Phi(T)=\sup_H H(T)\)，其中 \(H\) 遍历在整张欧氏平面上实现欧氏线距的所有相容普通复谱系统，张量按指定位置摆放。不要求这些系统对一般张量的价格一致，也不预设每个系统都对摆放的伸缩一次齐次。

**定理 1（嵌套线性码空间投影界）。** 定义
\[
a(A,B)=\min_{A\le K\le B}\Phi(T_K),
\]
其中最小值遍历 \(\mathbb F_q\)-线性子空间。对任意上述 \(A,B\) 和摆放、每个整数 \(n\ge1\) 及每个非零复张量 \(X\in(\mathbb C^E)^{\otimes n}\)，若
\[
p=\frac{\|\Pi_{A,B}^{\otimes n}X\|_F^2}{\|X\|_F^2}>0,
\]
则
\[
\boxed{\displaystyle
\Phi(X)+W(S)\log(1/p)\ \ge\ n\,a(A,B).
}
\tag{1}
\]
特别地，
\[
\boxed{\displaystyle
\min_{0\ne X\in\mathscr Q(A,B)^{\otimes n}}\Phi(X)
=n\,a(A,B).
}
\tag{2}
\]

本证明的关键不是对 \(|B/A|^n=q^{n(\dim B-\dim A)}\) 个陪集分别使用相关性界（第六节中该数为 \(q^{n\ell}\)），而是以下三个步骤：

1. 对任意具有共同线性参考码的**带符号信息集张量**建立边界通量比较。
2. 用最大值、最小值构成的线性分享编码，把同一个有限方向安排中各腔室预先指定的共同信息集变成达到统一制备上界的编码目标。
3. 对**整个逻辑振幅分布**进行有限群源极化，用一个具有逐行仿射结构的带符号目标获得 \(2^{-o(b)}\) 的相关性。这里 \(b\) 是额外引入的放大份数，不是原命题中的 \(n\)。

第三步特别允许原来的 \(n\) 份逻辑输入任意联合、任意相干。

### 1.1 使用的论文黑箱

以下记 OpenAI 的《Euclidean geometry in the asymptotic spectrum of tensors》（2026 年 11 月 24 日）为 [E]，《Arithmetic tensor geometry》（2026 年 12 月 11 日）为 [A]。[A] 的归一化宽度 \(\Delta(P)\) 即本文的 \(W(P)\)。

- [E] 的 `thm:flats`、`thm:flatlaw` 及 [A] 的 `thm:geometric-cost` 中普通谱系统的规则。对每个正直径有限点集 \(P\)，有 \(H=W(P)\log\varphi_P\)，其中 \(\varphi_P\) 对张量积乘性，对每点都分块的直和可加，且在逐点线性限制下不增。增删平凡因子保持 \(H\)，不要求保持不同点集上的 \(\varphi_P\)。非零单点张量价格为零，\(H(0)=-\infty\)。非零标量乘法和局部可逆变换保持价格。共同 \(d\) 值标签的价格为 \(W(P)\log d\)，特别地，二进制线的价格是距离。提取非零系数和从一点沿星形网络分发全部指标，分别给出非零张量价格的零下界和有限上界。
- [A] 附录 A 的 `thm:code-cut` 和 `prop:greedy`：仅对有限阿贝尔群的子群码张量及其仿射陪集使用高斯切割公式、投影顺序增量公式。
- [A] 的 `modular:lem:transfer-probes`（Testing an upper bound by wires）及 `modular:sec:flux` 开头的统一界与网络收缩规则。所谓**统一界** \(M\)，指在给定点集到任意完备普通复谱空间的每个非扩张像上，价格均至多为 \(M\)。对 \(\lambda\)-Lipschitz 像，相应上界为 \(\lambda M\)（\(\lambda>0\)）。测试网络输出时，可先进入保持价格的完备测地谱扩张，再将非扩张映射延拓到全部内部点；因而各因子的统一界相加给出收缩的统一界。移动一个 \(d\) 维指标的代价至多是移动距离乘以 \(\log d\)。
- [A] 的 `modular:lem:flux`（Boundary flux）的绝对小误差情形，以及 `modular:thm:flat` 的二维情形。

二维模谱平坦存在性和边界通量引理的完整底层证明不在这里重建；本文以这两项论文结论为外部输入。第七节的另一条论证所需的普通谱几何性质另在该节列出。

记 \(\sigma\) 为单位圆上的归一化方向测度，使任意一次正齐次可积函数 \(f\) 满足
\[
\int_{\mathbb S^1}f(g)\,d\sigma(g)
=\sqrt{2\pi}\,\mathbb E_{G\sim N(0,I_2)}f(G).
\]
在角坐标下 \(d\sigma=d\theta/2\)，故 \(\sigma(\mathbb S^1)=\pi\)。下文未另标区域的方向积分均在 \(\mathbb S^1\) 上进行。

具体地，\(\pi_I\) 表示向标号集合 \(I\) 的坐标投影，\(r_T(I)\) 表示张量按 \(I\mid I^c\) 展平所得复矩阵的秩；非零张量的平凡切割秩为 \(1\)。对有限阿贝尔群乘积中的子群 \(K\)，令 \(I_x(g,s)=\{j:g\cdot x_j>s\}\)，则上述子群公式为
\[
r_{T_K}(I)=\frac{|\pi_I K|\,|\pi_{I^c}K|}{|K|},
\qquad
H(T_K)=\frac12\int\int_{\mathbb R}
\log r_{T_K}(I_x(g,s))\,ds\,d\sigma(g).
\]
等价地，按 \(g\cdot x_j\) 降序排列标号，以固定次序打破并列，令 \(J_j(g)\) 为 \(j\) 的前驱集，则
\[
H(T_K)=\int\sum_j
\left(\log|\pi_{J_j(g)\cup\{j\}}K|
-\log|\pi_{J_j(g)}K|\right)g\cdot x_j\,d\sigma(g).
\]
并列组的增量求和后与组内次序无关。以上等式对每个 \(H\) 成立，故也给出 \(\Phi(T_K)\)。

所用的边界通量结论为：固定非空有限终端集 \(S_0\) 和有限个过原点的方向分界超平面。在尺度 \(N\to\infty\) 上，设各腿位于 \(y_j\in S_0\)，维数为正整数 \(d_j\)，且 \(\sum_j\log d_j=O(N)\)。若非零张量 \(B_N\) 的系数为 \(0,\pm1\)，每个开腔室指定的输入腿集 \(I_g\) 在该腔室内固定，且支集到这些输入腿的全部字母词为双射，则对满足
\(\|B'_N-B_N\|_\infty\le2^{-\omega(N)}\)
并具有统一界 \(M_N\ge0\) 的近似张量，有
\[
M_N\ge
\int\sum_{j\in I_g}(\log d_j)\,g\cdot y_j\,d\sigma(g)-o(N).
\]
腿及其维数、各腔室的输入腿集可以随 \(N\) 改变；终端集和方向分界安排须固定。

对普通系统，
\[
H\left(\sum_{j=1}^L Z_j\right)
\le\max_j H(Z_j)+W(S)\log L
\tag{3}
\]
适用于同格式的普通和，\(S\) 包含各项的全部非平凡位置，不需要各项正交。其理由是在 \(S\) 的每一点先取分块直和，再将各块映至共同输出空间。取上确界后仍有此不等式。在一般普通谱空间的像点集上，同一论证将 \(W(S)\) 换成该像点集的二进制共同标签价格；此价格由任一连接树的总长控制，因为在树上用二进制线和局部等值约束即可生成该标签。单点像的标签价格为零。下文称这一普通和上界中的附加项为选择器代价。

以下只使用
\[
\Phi(U\otimes V)\le\Phi(U)+\Phi(V),
\qquad
\Phi(U^{\otimes b})=b\Phi(U).
\tag{4}
\]
后一等式来自对同一个 \(H\) 先取幂，再取上确界。不会将一般张量积的上确界擅自拆成等式。

### 1.2 跨份线性子空间不会降低基准

先证明一个以后反复使用的有限维事实。

**引理 2（线性子空间的旗标分解）。** 对任意
\[
A^n\le K\le B^n
\]
有
\[
\Phi(T_K)\ge n\,a(A,B).
\tag{5}
\]

**证明。** 将 \(E^n\) 的元素写为 \((z_1,\ldots,z_n)\)。定义
\[
K_j=\{u\in E:\exists v\in E^{n-j},\ (0^{j-1},u,v)\in K\}.
\]
这是第 \(j\) 个逐次核商的像，并满足
\[
A\le K_j\le B,\qquad
\dim K=\sum_{j=1}^n\dim K_j.
\tag{6}
\]

对物理坐标集合 \(I\subseteq[m]\)，令 \(\pi_I\) 同时投影所有份的这些坐标。则
\[
\dim\pi_I K\ge\sum_{j=1}^n\dim\pi_I K_j.
\tag{7}
\]
确实，对每个 \(j\)，选取 \(\pi_I K_j\) 的一组基，并将其提升为 \(K\) 中前 \(j-1\) 份均为零的向量。这些提升向量投影后按首个可能非零份呈三角结构，因而线性无关。

把同一论证用于 \(I^c\)。由子群切割秩公式，
\[
\begin{aligned}
\log r_{T_K}(I)
&=w\big(\dim\pi_I K+\dim\pi_{I^c} K-\dim K\big)\\
&\ge \sum_{j=1}^n\log r_{T_{K_j}}(I).
\end{aligned}
\tag{8}
\]
这里所有份采用同一摆放，因此每个几何切割恰好同时选取各份的同一坐标集合 \(I\)。若有物理位置重合，式 (8) 仍可按标号腿计算，而积分只使用不拆开同点标号的切割。

对式 (8) 使用 `thm:code-cut` 积分，得到
\[
\Phi(T_K)\ge\sum_j\Phi(T_{K_j})\ge n\,a(A,B).
\]
证毕。

这个结论已经排除了题目所提的“跨份线性逻辑子空间严格击败单份基准”这类反例。下面的难点是去掉线性及等振幅限制。

---

## 二、任意共同信息集的正交边界估计

本节给出第一个核心引理。它将 Wang、Zhan 的对偶校验格盒与 Bergamo 所用的正交分解结合起来，但不要求信息集一定是投影最高的一半字母。

### 2.1 信息集与通量

令 \(J\) 是有限非空的标量端口集合，每个端口的字母表为 \(\mathbb F_q\)，位置为 \(z_j\in\mathbb R^2\)。允许不同端口位于同一点。

设有限个过原点的直线将方向空间分成若干开腔室。称不在这些直线上的非零方向为一般方向。对每个开腔室 \(\Gamma\) 指定 \(I_\Gamma\subseteq J\)，记 \(I_g=I_\Gamma\) 当 \(g\in\Gamma\)，并记这一整族选择为 \(\mathcal I\)。

设
\[
Y=\sum_{c\in\mathcal D}\epsilon_c|c\rangle,\qquad
\epsilon_c\in\{-1,1\},
\qquad \mathcal D\subseteq\mathbb F_q^J.
\]
假设存在一个线性参考码 \(K\le\mathbb F_q^J\)，使每个腔室的
\[
\pi_{I_g}:\mathcal D\longrightarrow\mathbb F_q^{I_g},
\qquad
\pi_{I_g}:K\longrightarrow\mathbb F_q^{I_g}
\tag{9}
\]
都是双射。

特别地，所有 \(I_g\) 的大小相同，记为 \(r=\dim K\)，而
\[
\|Y\|_F^2=q^r.
\]

定义指定信息集的通量
\[
F_{\mathcal I}(z)
=w\int\sum_{j\in I_g}g\cdot z_j\,d\sigma(g).
\tag{10}
\]
这个定义只根据指定的信息集计算；**没有假设它是一般张量的谱价格。**

记 \(S_z=\{z_j:j\in J\}\)，并取一个方便的选择器代价上界
\[
D_z=\sum_{z\in S_z}\|z\|.
\tag{11}
\]
这里的求和只遍历不同位置。以原点为中心的星形网络给出这个上界，在任意非扩张像上也成立。

**引理 3（正交边界估计）。** 在假设 (9) 下，若
\[
Y=Z_1+Z_0,\qquad
\langle Z_1,Z_0\rangle_F=0,
\qquad
\alpha=\frac{\|Z_1\|_F^2}{\|Y\|_F^2},
\]
则
\[
\boxed{\displaystyle
F_{\mathcal I}(z)
\le \alpha\Phi(Z_1)+(1-\alpha)\Phi(Z_0)
+D_z\mathsf h_2(\alpha),
}
\tag{12}
\]
其中 \(\mathsf h_2(u)=-u\log u-(1-u)\log(1-u)\) 是二元 Shannon 熵。若某权重为零，删除相应价格项，不作 \(0\cdot(-\infty)\) 的运算。

### 2.2 证明：探针与格盒

先设 \(0<\alpha<1\)。端点情形只需保留唯一非零项。

固定任意 \(\delta>0\)。对 \(Z_1,Z_0\) 分别应用 `modular:lem:transfer-probes`，测试时选取原点为辅助中心。取两个有限测试点集之并 \(U\supseteq S_z\cup\{0\}\)，并按重数合并两组探针，得到共同的二进制线积 \(P\)，其欧氏总长度为 \(w_P\)。同点的平凡探针可删除；\(U\) 中未承载端口的测试点仍予保留。对 \(U\) 的任意非扩张像均有
\[
H(Z_i)+H(P)\le\Phi(Z_i)+\delta+w_P,\qquad i=0,1.
\tag{13}
\]
其他探针的加入只增加不超过其原长度的价格，所以两项确实可以共用同一组探针。

将 \(Y\) 视作一个主分量，每条探针视作一个独立的二端口分量。对每个分量 \(\nu\)，用以下参数：

- \(m_\nu\)：端口总数；
- \(d_\nu\)：所指定的信息集大小；
- \(a_\nu\)：字母表大小。

记各分量互不相交的端口标号集为 \(J_\nu\)，参考码为 \(K_\nu\)，指定信息集为 \(I_{\nu,g}\subseteq J_\nu\)。主分量的参数是 \((|J|,r,q)\)，参考码为 \(K\)，信息集为 \(I_g\)；探针的参数是 \((2,1,2)\)，参考码是二元重复码，信息端口取投影较高的一端。将方向划分细化以包括所有探针的投影次序。各分量的对偶码均相对于 \(\mathbb F_{a_\nu}\) 上的标准双线性点积定义。

**格盒坐标按端口建立，而不是按不同物理位置建立。** 给每个端口 \(j\) 一个独立的抽象格基向量 \(e_j\)，总数记为 \(s\)。定义线性映射
\[
\pi:\mathbb R^s\to\mathbb R^2,\qquad
\pi(e_j)=z_j,
\]
其中探针端口使用各自的实际位置。即使若干 \(z_j\) 相同，格坐标仍然不同。

对正整数 \(R\)，令
\[
\mathcal O_R=\{0,\ldots,R-1\}^s.
\]
在每个 \(o\in\mathcal O_R\) 放置一个 \(Y\otimes P\)，其端口 \(j\) 位于
\[
\frac{\pi(o+e_j)}R.
\]

对分量 \(\nu\) 的每个格点
\[
y\in\bigcup_{j\in J_\nu}(\mathcal O_R+e_j)
\]
放置一个对偶码校验张量 \(T_{K_\nu^\perp}\)，其全部端口均位于 \(\pi(y)/R\)。若 \(y-e_j\in\mathcal O_R\)，就将相应校验端口连到该格盒块的端口 \(j\)；否则将它保留为外部端口。不同格点或不同分量即使占据同一物理位置，也只收缩上述指定的端口。

每个校验张量都只占一个点，所以价格为零。

### 2.3 证明：所有腔室的共同可读性

对一个固定腔室，主块以 \(I_g\) 为输入，以其补集为输出。对偶校验以 \(I_g^c\) 为输入，以 \(I_g\) 为输出。

这是合法的，因为
\[
\pi_{I_g^c}:K^\perp\to\mathbb F_q^{I_g^c}
\]
是双射。若一个对偶码字在 \(I_g^c\) 上为零，它与 \(K\) 的配对只使用 \(I_g\) 上的坐标，而 \(K\) 在 \(I_g\) 上投影满射，故该对偶码字为零。再比较维数即可得到双射。

探针分量也满足相同的互补信息集性质。可对所有分量同时定义格点质量
\[
\mu_g(y)=\sum_\nu\sum_{j\in J_\nu\setminus I_{\nu,g}}y_j.
\]
从块经一个输出端口 \(j\) 到校验时，格点由 \(o\) 变为 \(o+e_j\)，质量增加 \(1\)；从校验经一个块的输入端口 \(j\) 到块时，格点由 \(y\) 变为 \(y-e_j\)，质量不变。因而按质量递增、同质量时先校验后块，得到共同的无环处理顺序。外部输入恰为各校验中未连接的 \(J_\nu\setminus I_{\nu,g}\) 端口；其余未连接端口为外部输出。

这个顺序不要求 \(I_g\) 中的所有物理投影都高于补集，因而也适用于后面构造的任意信息集。

在每条内部边上独立放置一个带符号置换矩阵。它的底层字母置换是双射，不破坏上述唯一延拓。固定这些边矩阵后，任一腔室的全部外部输入赋值都唯一确定完整内部赋值和其余外部数据。

因此理想边界张量 \(\mathcal B\) 满足：

1. 系数均为 \(0,\pm1\)；
2. 在每个腔室，其支集向指定外部输入的投影都是双射；
3. 各腔室所读的是同一个张量，内部置换及符号不依赖于方向。

### 2.4 证明：边界规模与通量

取 \(\tau\) 个端口彼此分离的平行格盒，定义
\[
\tau=R^3,\qquad
N=\tau R^{s-1},\qquad
V_R=\tau R^s=RN,
\]
其中 \(N\) 是边界尺度，\(V_R\) 是主块总数。

设 \(M_\nu\) 为一个格盒内分量 \(\nu\) 的校验数。它是有限个平移格盒之并的大小，故
\[
M_\nu-R^s=O(R^{s-1}).
\]
具体地，固定一个端口的平移格盒，另外每个平移只可能在常数厚度的边界层中增加格点。

每种端口有 \(M_\nu-R^s\) 个外部副本，因而总外部比特数为
\[
\tau\sum_\nu m_\nu(M_\nu-R^s)\log a_\nu=O(N).
\tag{14}
\]
外部输入比特数为
\[
A_R=\tau\sum_\nu(m_\nu-d_\nu)(M_\nu-R^s)\log a_\nu
=O(N).
\tag{15}
\]
特别地，它不依赖于腔室。

计算外部输入通量时，先计入每个校验的全部输入，再减去由存在的块提供的输入。每个校验的输入数固定且所有端口共点，它的全部输入贡献是 \(g\) 的线性函数，积分为零。

对每个块 \(o\) 和分量 \(\nu\)，减去内部输入所贡献的有符号表达式为
\[
\begin{aligned}
&-\frac{\log a_\nu}{R}
\sum_{j\in J_\nu\setminus I_{\nu,g}}(\pi(o)+z_j)\cdot g\\
&=\frac{\log a_\nu}{R}
\left(\sum_{j\in I_{\nu,g}}z_j
-\sum_{j\in J_\nu}z_j
-(m_\nu-d_\nu)\pi(o)\right)\cdot g.
\end{aligned}
\]
括号内后两项与 \(g\) 的选择无关，点乘 \(g\) 后积分为零。第一项对主分量给出 \(F_{\mathcal I}(z)/R\)，对每条二进制探针给出其长度除以 \(R\)。
于是未作网格取整的总通量恰好为
\[
N\bigl(F_{\mathcal I}(z)+w_P\bigr).
\tag{16}
\]

### 2.5 证明：正交性消去相干交叉项

将每个主块展开为 \(Z_1+Z_0\)，保持探针和校验不变。用
\[
\omega\in\{0,1\}^{V_R}
\]
记录各块取哪一项，记所得边界张量为 \(\mathcal B_\omega\)。

现在对所有平行格盒的每条内部边独立抽取均匀带符号置换，在理想张量及全部展开项中使用同一批抽取结果。对一条字母表大小为 \(a\) 的边，写 \(U_{ij}=\xi_j\mathbf1_{i=\varpi(j)}\)，其中 \(\varpi\) 是均匀置换，\(\xi_j\) 是相互独立且独立于 \(\varpi\) 的均匀实符号。于是
\[
\mathbb E\, U_{ij}\overline{U_{i'j'}}
=\frac1a\,\mathbf1_{i=i'}\mathbf1_{j=j'}.
\tag{17}
\]
这是因为独立符号消去不同被置换字母的交叉项，而均匀置换使剩余位置均匀。

在两个展开项的 Frobenius 内积中逐边使用 (17)，外部端口则由内积直接配对，得到
\[
\mathbb E\langle\mathcal B_\omega,\mathcal B_{\omega'}\rangle
=
2^{A_R}
\prod_{v=1}^{V_R}
\frac{\langle Z_{\omega_v},Z_{\omega'_v}\rangle}
{\|Y\|_F^2}.
\tag{18}
\]
为核对常数，式 (17) 使两个展开项在每条边的两个半边上分别配对，并留下因子 \(a_\nu^{-1}\)，故剩余求和分解成各局部张量的内积。理想块及对应校验的平方范数分别是 \(a_\nu^{d_\nu}\) 和 \(a_\nu^{m_\nu-d_\nu}\)。全部理想因子给出
\[
\prod_\nu
a_\nu^{d_\nu V_R+(m_\nu-d_\nu)\tau M_\nu-m_\nu V_R}
=2^{A_R}.
\]
将每个主块的理想平方范数换成相应的交叉内积，就得到式 (18)。

例如，取无探针的二元二端口重复码，\(R=2\)。单盒有 \(4\) 个块，两个平移格盒各有 \(4\) 点、交集有 \(2\) 点，故有 \(6\) 个校验、\(8\) 条内边和 \(4\) 个外部端口，其中 \(2\) 个为输入。该盒的理想因子乘积为 \(2^{4+6-8}=2^2\)，与输入词数相符。

由 \(Z_1\perp Z_0\)，不同 \(\omega\) 的交叉期望全部为零。

固定 \(0<\eta<\min(\alpha,1-\alpha)\)。舍弃满足
\[
\left|\frac{|\omega|}{V_R}-\alpha\right|>\eta
\]
的所有展开项，记其和为 \(\mathcal E\)。由式 (18)，
\[
\mathbb E\|\mathcal E\|_F^2
=
2^{A_R}
\Pr\left(
\left|\frac{\operatorname{Bin}(V_R,\alpha)}{V_R}-\alpha\right|>\eta
\right)
\le 2^{A_R+1}e^{-c_{\alpha,\eta}V_R},
\tag{19}
\]
其中 \(c_{\alpha,\eta}>0\)。最后一步可直接对独立 Bernoulli 变量使用指数矩估计：中心化变量的对数矩母函数在零点的值和一阶导数均为零，故取足够小的正、负指数参数分别控制两侧偏差。

因为 \(A_R=O(N)\) 而 \(V_R=RN\)，对每个充分大的 \(R\)，存在一组对全部展开项及全部腔室共同固定的内部边矩阵，使
\[
\|\mathcal E\|_\infty
\le\|\mathcal E\|_F
\le 2^{(A_R+1)/2}e^{-c_{\alpha,\eta}V_R/2}
=2^{-\omega(N)}.
\tag{20}
\]

这里并没有将不同展开项错误地视作独立随机变量；使用的是式 (18) 给出的二阶正交性。

### 2.6 证明：保留项的统一价格

在每个抽象格盒中心 \(o\) 先固定 \(\tau\) 个平行块中取 \(Z_1\) 的次数 \(k_o\)，并记 \(\alpha_o=k_o/\tau\)。

固定全部计数后，各中心的位置选择构成笛卡尔积，因此由收缩的多重线性，可以在收缩校验之前先分别求和。测试任一非扩张像时，按第 1.1 节的延拓规则同时纳入所有内部点以及每个中心的测试点集 \((\pi(o)+U)/R\)。这也纳入了星形中心 \(\pi(o)/R\)。

具体地，在给定像上记各位置选择的主块乘积为 \(C_\xi\)，该中心全部平行块的共同探针因子为 \(P_o\)。冻结的边矩阵可留在收缩中，也可逐腿吸收到块中。因为它们不随 \(\xi\) 改变，探针可以提出普通和。若 \(\delta_o\) 为主端口像点集的二进制共同标签价格，则
\[
H\left(\left(\sum_\xi C_\xi\right)\otimes P_o\right)
\le\max_\xi H(C_\xi\otimes P_o)
+\delta_o\log\binom{\tau}{k_o}.
\]
这里先在主端口上用普通和规则，再用同一个 \(H\) 对乘积的可加性，因而不必在探针位置设置选择器。主端口像的星形树总长至多为 \(D_z/R\)，故该中心的选择器代价至多为
\[
\frac{D_z}{R}\log\binom{\tau}{k_o}
\le \frac{\tau D_z}{R}\mathsf h_2(\alpha_o).
\]
最后一个不等式来自二项展开中参数为 \(k_o/\tau\) 的对应项不超过 \(1\)，端点直接成立。测试点集 \(U\) 到该中心的像为 \(1/R\)-Lipschitz，故由式 (13) 的**统一界**伸缩规则及局部可逆性，该中心的总价格至多为
\[
\frac{\tau}{R}\left[
\alpha_o\Phi(Z_1)+(1-\alpha_o)\Phi(Z_0)
+w_P+\delta+D_z\mathsf h_2(\alpha_o)\right].
\]
这不要求任一固定普通谱系统对所有张量均一次齐次。

令
\[
\bar\alpha=R^{-s}\sum_o\alpha_o.
\]
在全部格盒中心求和，并用二元熵的凹性，得到每个固定计数表的统一价格上界
\[
N\left[
\bar\alpha\Phi(Z_1)+(1-\bar\alpha)\Phi(Z_0)
+w_P+\delta+D_z\mathsf h_2(\bar\alpha)
\right].
\tag{21}
\]
这里 \(|\bar\alpha-\alpha|\le\eta\)。

还有两个边界通量引理的技术条件必须处理。

第一，所有边界点在固定有界区域内。给定 \(\rho>0\)，将它们移动到距离不超过 \(\rho\) 的固定非空有限网格。若式 (14) 的总比特数为 \(B_R\)，运输的额外统一价格至多为 \(\rho B_R\)，通量的绝对变化至多为 \(\pi\rho B_R\)，均为 \(O(\rho N)\)。保留原来的方向安排及输入状态；只将同一网格点上、在每个原腔室中输入状态都相同的腿合组。组数由网格和腔室数控制，空组可补一维因子。移动和合组只重新标记坐标，保持总比特数、支集双射及逐项误差。

第二，计数表总数至多
\[
(\tau+1)^{R^s}.
\]
在固定网格上对所有保留计数表求和，额外代价至多
\[
O_\rho(R^s\log(\tau+1))=o(N).
\tag{22}
\]
固定网格的树长等常数允许依赖于先前已经选定的探针、端口和 \(\rho\)，但不依赖于 \(R\)。

因此，对式 (21) 在所有保留计数表上取最大值，再加运输及式 (22) 的开销，就得到保留和的非负统一上界。理想边界仍非零且具有带符号双射支集；由式 (20)，保留和在充分大的 \(R\) 下也非零。固定有限终端集、固定有限方向安排、总比特数 \(O(N)\) 和逐项绝对误差的条件均满足，可以应用 `modular:lem:flux`。

应用该引理，将式 (16) 与式 (21) 比较，先令 \(R\to\infty\)，再令 \(\rho\downarrow0\)。探针长度 \(w_P\) 在两边消去，得到
\[
F_{\mathcal I}(z)
\le
\max_{|\theta-\alpha|\le\eta}
\left[
\theta\Phi(Z_1)+(1-\theta)\Phi(Z_0)
+D_z\mathsf h_2(\theta)
\right]+\delta.
\]
最后令 \(\eta,\delta\downarrow0\)，即为式 (12)。

若 \(\alpha=0\) 或 \(1\)，只使用唯一非零项，不作概率展开和位置选择，其余论证不变。证毕。

### 2.7 有制备上界时的带符号相关性

以下推论是下一节的接口。

**推论 4。** 在引理 3 的信息集假设下，记
\[
F_0=F_{\mathcal I}(z).
\]
设 \(Z\ne0\)，且
\[
f=\frac{|\langle Y,Z\rangle|^2}{\|Y\|_F^2\|Z\|_F^2}>0.
\]
假设对每个 \(k\ge1\) 及每个 \(\lambda\in\mathbb C\)，只要差张量非零，就有
\[
\Phi(Y^{\otimes k}-\lambda Z^{\otimes k})\le kF_0.
\tag{23}
\]
则
\[
\boxed{\Phi(Z)+D_z\log(1/f)\ge F_0.}
\tag{24}
\]

**证明。** 将 \(Y^{\otimes k}\) 正交分解为其在 \(Z^{\otimes k}\) 所张成直线上的投影 \(C_k\) 与余项 \(L_k\)。投影的相对平方范数是 \(p_k=f^k\)。

\(Y^{\otimes k}\) 的信息集取原信息集的 \(k\) 个副本，线性参考码取 \(K^k\)，通量为 \(kF_0\)，不同端口的位置集合不变。

引理 3 和式 (23) 给出
\[
kF_0\le
p_k k\Phi(Z)+(1-p_k)kF_0+D_z\mathsf h_2(p_k).
\]
因此
\[
F_0-\Phi(Z)
\le\frac{D_z\mathsf h_2(p_k)}{kp_k}
\le D_z\left(\log(1/f)+\frac{\log e}{k}\right).
\]
这里使用了 \(-(1-u)\ln(1-u)\le u\) 及 \(\log(1/p_k)=k\log(1/f)\)。对 \(0<f<1\) 令 \(k\to\infty\) 即得结论。若 \(f=1\)，则 \(Z\) 与 \(Y\) 成比例，直接使用引理 3 的单项情形。证毕。

**注意：** (23) 是实质性假设。例如在两个不同点上取 \(Y=Z\) 为 \(q\) 元重复码张量，每个腔室总选第一个端口为信息集。式 (9) 成立，但 \(F_0=0\)，而 \(\Phi(Y)>0\)，故 (23) 在 \(k=1,\lambda=0\) 时已经失败。下一节专门构造一种编码，使所需的余项上界成立。

---

## 三、把任意信息集变成具有制备上界的方向编码

本节证明一个不要求 \(X\) 具有任何码结构的比较定理。

**定理 5（任意方向信息集的近似比较）。** 设
\[
Y=\sum_{c\in\mathcal D}\epsilon_c |c\rangle
\]
的系数满足 \(\epsilon_c\in\{-1,1\}\)，且 \(\mathcal D\) 及同一个线性参考码 \(K\) 满足式 (9)。现在端口的位置记为 \(x_j\)，均在固定非空有限点集 \(S\) 上。方向安排由 \(d\ge1\) 条过原点的直线给出，取其单位法向量 \(n_1,\ldots,n_d\)。若原安排没有分界直线，可以任添一条而保持信息集不变。

记
\[
R_0=\max_{x\in S}\|x\|,\qquad
\delta(g)=\min_{1\le a\le d}|g\cdot n_a|,
\]
并对 \(L>0\) 定义
\[
\rho_L=R_0\,\sigma\{g:\delta(g)\le R_0/L\}.
\tag{25}
\]
则 \(\rho_L\to0\)。

对任意非零同格式复张量 \(X\)，若
\[
f=\frac{|\langle Y,X\rangle|^2}{\|Y\|_F^2\|X\|_F^2}>0,
\]
则
\[
\boxed{\displaystyle
\Phi(X)\ge
w\int\sum_{j\in I_g}g\cdot x_j\,d\sigma(g)
-w|J|\rho_L-2dL\log(1/f).
}
\tag{26}
\]

式 (26) 对每个 \(L>0\) 成立。这里最重要的量词是：**固定方向安排和 \(L\) 后，相关性损失的系数 \(2dL\) 不随端口数 \(|J|\) 增长。** 同一位置可以有任意多条不同端口。

### 3.1 方向高度函数

对每个开腔室 \(\Gamma\)，存在符号 \(\varepsilon_{\Gamma,a}\in\{\pm1\}\)，使得
\[
\Gamma=\{g:\varepsilon_{\Gamma,a}g\cdot n_a>0\ \text{对所有 }a\}.
\]
令
\[
h_\Gamma(g)
=L\min_{1\le a\le d}\varepsilon_{\Gamma,a}g\cdot n_a.
\]
对每条端口 \(j\)，令
\[
h_j(g)=\max_{\Gamma:\,j\in I_\Gamma}h_\Gamma(g).
\tag{27}
\]
若最大值的索引集为空，改用
\[
h_j(g)=-L|g\cdot n_1|.
\]

这些函数都可以写成有限个线性型的最大值、最小值公式，其叶子位置属于
\[
\mathcal L_L=\{\pm L n_a:1\le a\le d\}.
\tag{28}
\]
对于一般方向，
\[
h_j(g)>0\iff j\in I_g,\qquad |h_j(g)|\ge L\delta(g).
\tag{29}
\]
因为在所在腔室中，相应的全部有向法向量都取正值；不同腔室至少有一个符号发生反转。

### 3.2 线性分享编码与其精确价格

对式 (27) 的每个最大值、最小值公式建立二叉树，所有重复出现的子公式都使用独立叶子寄存器。

每条端口的根字母 \(c\in\mathbb F_q\) 按以下方式编码：

- 最大值节点将父字母复制给两个子节点；
- 最小值节点枚举所有 \(a,b\in\mathbb F_q\) 满足 \(a+b=c\) 的拆分。

在叶子处输出相应字母，位置取产生该线性型的点。所得复线性映射记为 \(U_j\)，所有端口的乘积映射记为
\[
U=\bigotimes_{j\in J}U_j.
\]

若第 \(j\) 棵树有 \(s_j\) 个拆分节点，则给定根字母后恰有 \(q^{s_j}\) 个不同叶子词。全部叶子唯一恢复根和每个内部字母，故不同根的叶子词集不交。因此
\[
U_j^\dagger U_j=q^{s_j}I,\qquad
U^\dagger U=q^{\sum_j s_j}I.
\tag{30}
\]
特别地，\(U\) 保持归一化的平方相关性。

令 \(E_j(c)\) 为根字母固定为 \(c\) 时的叶子词集，并记 \(E_j^{\mathrm{all}}=\bigcup_{c\in\mathbb F_q}E_j(c)\)。复制和拆分的约束都是齐次线性方程，且完整叶子唯一恢复内部赋值。因此 \(E_j(0)\) 和 \(E_j^{\mathrm{all}}\) 分别是维数 \(s_j\) 和 \(s_j+1\) 的线性空间，\(E_j(c)\) 是 \(E_j(0)\) 的仿射陪集。

给定一个叶子子集，其观测有两种可能：

- 该观测确定根字母；
- 每个根字母都具有完全相同的可行观测集。

确实，对叶子子集 \(F\)，各 \(\pi_F E_j(c)\) 是 \(\pi_F E_j(0)\) 的陪集，从 \(c\) 到该商空间的映射是线性的。一维根空间上的这个映射或者单射，或者为零，分别对应上述两种情形。

在复制节点，只要一个子树确定其输入就能恢复父字母；若两个子树都不能确定，给定的可行观测在每个父字母下都能分别实现。在拆分节点，若至少有一个子树不能确定其输入，则可先取另一子树的一个可行输入，再按任意给定的父字母补出前一子树的输入；只有两个子字母都确定时才确定父字母。因此按投影从高到低暴露叶子时，首次确定高度在复制节点取两个子高度的最大值，在拆分节点取最小值。由叶子向根归纳，第 \(j\) 个根首次被确定的投影高度恰为 \(h_j(g)\)。并列叶子按固定次序暴露，不影响该高度。

令 \(b_j(g)\) 为对线性空间 \(E_j(0)\) 按此顺序进行投影维数贪心增量时，各个增量乘以对应叶子投影的总和，令
\[
\beta_j=\int b_j(g)\,d\sigma(g).
\]

把 \(U_j\) 视为张量 \(\sum_c|c\rangle\otimes U_j|c\rangle\)，将根腿放在点 \(z\)。其系数是根与叶子之间线性关系的指示函数。在包括根腿的投影次序中，设某一前缀的叶子集合为 \(F\)。此前缀的投影维数等于
\[
\dim\pi_F E_j(0)
+\mathbf1_{\{\text{根腿已暴露或 }F\text{ 已确定根字母}\}}.
\]
第一项给出条件增量，后一指示量恰好跳升一次，高度为 \(\max(h_j(g),g\cdot z)\)。因此由 `prop:greedy`，
\[
H(U_j\text{ 的根腿位于 }z)
=
w\left[
\beta_j+\int\max(h_j(g),g\cdot z)\,d\sigma(g)
\right].
\tag{31}
\]
这一步使用的是**编码映射本身的线性子群张量**，而不是对 \(X\) 使用切割公式。

记
\[
B_0=w\sum_{j\in J}
\left[\beta_j+\int(h_j(g))_+\,d\sigma(g)\right]
\tag{32}
\]
以及
\[
C_x=w\sum_{j\in J}
\left[\beta_j+
\int\max(h_j(g),g\cdot x_j)\,d\sigma(g)\right].
\tag{33}
\]

通过将编码映射的输入腿与原张量在对应点局部收缩，有
\[
\Phi(UX)\le\Phi(X)+C_x.
\tag{34}
\]

另一方面，对每个正整数 \(k\) 和每个非零联合输入 \(R\in(\mathbb C^{\mathbb F_q^J})^{\otimes k}\)，可将全部输入腿先置于原点，在那里 \(R\) 的价格为零，再与根腿均位于原点的编码映射收缩。由式 (31)、(32) 和逐个 \(H\) 的乘积可加性，
\[
\Phi(U^{\otimes k}R)\le kB_0.
\tag{35}
\]

这里式 (35) 对任意联合输入成立，并不限于乘积输入。

### 3.3 编码后的共同信息集

先用所有不同叶子位置 \(y,y'\in\mathcal L_L\) 的投影相等直线 \(g\cdot(y-y')=0\) 细化原方向安排，并为同点叶子固定标号次序。这样各棵树上的贪心选择在每个细化后的开腔室内固定。细化仅用于验证式 (9)，不改变原信息集，也不改变式 (25)、(26) 中采用的 \(d\) 和 \(\rho_L\)。对一个固定一般方向，在第 \(j\) 棵树上按以下规则选择输入叶子：

- 若 \(j\in I_g\)，取不固定根时全部叶子词空间的贪心信息集；
- 若 \(j\notin I_g\)，取根固定为零时 \(E_j(0)\) 的贪心信息集。

第一类信息集大小为 \(s_j+1\)，其坐标泛函构成 \(E_j^{\mathrm{all}}\) 的对偶空间的一组基，输入叶子能够恢复根字母和所有叶子。第二类大小为 \(s_j\)，投影在 \(E_j(0)\) 上为到全部输入词的线性双射，故在每个 \(E_j(c)\) 上也为到全部输入词的仿射双射。这样，一旦给定根字母，就能够恢复第二类的所有叶子，而且所选输入叶子可以自由取值。

先由第一类输入恢复 \(I_g\) 中的全部根，再由式 (9) 恢复其余的根，最后恢复第二类的叶子。这证明编码后的支集投影到所选输入叶子是双射。

同样的论证适用于 \(K\) 的编码。具体地，编码后的参考码是
\[
\{(v_j)_{j\in J}:\exists c\in K,\ v_j\in E_j(c_j)\ \text{对所有 }j\}.
\]
它是线性关系与根码约束的联合解空间向叶子坐标的投影，因而是线性子空间，且对所有细化腔室共用。

此外，\(UY\) 的系数仍为 \(0,\pm1\)，因为完整叶子唯一确定根词，不会发生不同根词的振幅相加。

所选输入叶子的投影总和，在第 \(j\) 棵树上的贡献是
\[
b_j(g)+\mathbf1_{j\in I_g}h_j(g)
=b_j(g)+(h_j(g))_+.
\]
因此其总通量正好是 \(B_0\)。

现在对 \(UY,UX\) 使用推论 4。式 (35) 保证了该推论所需的全部余项上界，因为
\[
(UY)^{\otimes k}-\lambda(UX)^{\otimes k}
=
U^{\otimes k}(Y^{\otimes k}-\lambda X^{\otimes k}).
\]
由式 (28)，所有输出位置的星形树总长至多 \(2dL\)。结合式 (30)，得到
\[
\Phi(UX)+2dL\log(1/f)\ge B_0.
\tag{36}
\]

### 3.4 恢复原位置的通量

由式 (34)、(36)，
\[
\Phi(X)+2dL\log(1/f)\ge B_0-C_x.
\tag{37}
\]

写 \(u_j=g\cdot x_j\)。当 \(\delta(g)>R_0/L\) 时，式 (29) 给出
\[
(h_j)_+-\max(h_j,u_j)
=
-\mathbf1_{j\notin I_g}u_j.
\]
对一般方向，左边减去右边，在 \(h_j>0\) 时为 \(-(u_j-h_j)_+\)，在 \(h_j<0\) 时为 \(-(h_j-u_j)_+\)。两者的绝对值均不超过 \(|u_j|\le R_0\)，故剩余方向上的误差由式 (25) 控制。

又因为 \(\int u_j\,d\sigma=0\)，
\[
\int-\mathbf1_{j\notin I_g}u_j\,d\sigma
=\int\mathbf1_{j\in I_g}u_j\,d\sigma.
\]
所以
\[
B_0-C_x
\ge w\int\sum_{j\in I_g}u_j\,d\sigma-w|J|\rho_L.
\tag{38}
\]
有限条直线与单位圆的交集是零测集，因此 \(\rho_L\to0\)。式 (37)、(38) 即得定理 5。证毕。

这一编码步骤允许后面使用随放大份数增长的任意多条端口，而编码端点始终来自固定的有限集合 \(\mathcal L_L\)。

---

## 四、有限群源极化：从任意逻辑振幅得到一个共同参考码

接下来解决真正的码空间问题。

本节的所有 Shannon 熵均为经典概率分布的熵，记为 \(\mathsf H\)。它们只用于构造高相关性的带符号目标，不被假定为一般张量的谱价格。二分递归的背景可参见 E. Arıkan，*Source Polarization*（ISIT，2010）；有限阿贝尔群上的多层极化可参见 A. G. Sahebi、S. S. Pradhan，*Multilevel Channel Polarization for Arbitrary Discrete Memoryless Channels*（IEEE Transactions on Information Theory，2013）。下面直接证明所需的条件陪集版本，尤其证明每一行可使用不依赖于实际前缀值的固定子空间。

### 4.1 一个自包含的弱极化引理

**引理 6（有限向量空间上的条件陪集极化）。** 令 \(G\) 是固定的有限维 \(\mathbb F_q\)-向量空间，\(q\) 为素数。设 \(U\) 是 \(G\) 上具有任意分布的随机变量。

对每个 \(b=2^k\)，存在一个可逆矩阵
\[
R_b\in\operatorname{GL}_b(\mathbb F_q).
\]
若 \(U_1,\ldots,U_b\) 是 \(U\) 的独立副本，令
\[
(U'_1,\ldots,U'_b)=R_b(U_1,\ldots,U_b).
\]
则对每个这样的 \(b\)，可以依照源分布、变换和行号选取不依赖于已观察前缀取值的线性子空间
\[
M_1,\ldots,M_b\le G
\]
使得，记
\[
h_i=\mathsf H(U'_i\mid U'_{<i}),\qquad
e_i=\mathsf H(U'_i+M_i\mid U'_{<i}),
\]
有
\[
\boxed{\displaystyle
\sum_{i=1}^b
\left(\left|h_i-\log|M_i|\right|+e_i\right)=o(b).
}
\tag{39}
\]
这里 \(U'_i+M_i\) 是商群 \(G/M_i\) 中的陪集变量。式 (39) 的极限沿 \(b=2^k\to\infty\) 取，固定 \(G\) 和 \(U\) 的分布；不要求对增长的群一致。整列变换 \(R_b\) 可预先选定而与源分布无关。

**证明。**

先考虑一个带有限侧信息的随机变量 \((U,Y)\)。设 \(P\) 表示随机条件分布 \(\mathcal L(U\mid Y)\)，令 \(Q\) 为独立同分布的条件分布副本。

对两份独立的 \((U,Y)\)，应用可逆变换
\[
(U_1,U_2)\longmapsto (U_1+U_2,U_2).
\]
子问题分别为
\[
(U_1+U_2;Y_1,Y_2),\qquad
(U_2;Y_1,Y_2,U_1+U_2).
\]
若原条件熵为 \(h\)，两子问题的条件熵分别为 \(h+\Delta\)、\(h-\Delta\)，其中
\[
\Delta=\mathbb E[\mathsf H(P*Q)-\mathsf H(P)]\ge0.
\tag{40}
\]
非负性来自卷积是平移分布的混合及熵的凹性；两个子问题的条件熵之和为 \(2h\)，来自可逆变换和链式法则。

我们先证明：若 \(\Delta\) 很小，则存在一个**固定**子空间 \(M\)，使
\[
\bigl|h-\log|M|\bigr|+\mathsf H(U+M\mid Y)
\]
很小，且这个蕴含只依赖于有限群 \(G\)。

对 \(a\in G\)，定义
\[
d_a=\mathbb E\,\|\tau_aP-P\|_{\mathrm{TV}},
\qquad
r_a=\mathbb E\sum_{x\in G}P(x)P(x+a),
\]
其中 \((\tau_a P)(x)=P(x-a)\)，总变差距离采用 \(\|P-Q\|_{\mathrm{TV}}=\frac12\sum_x|P(x)-Q(x)|\)。特别地，\(d_a,r_a\) 已对侧信息取平均，并不依赖其实际取值。

函数
\[
x\longmapsto -x\log_2x+\frac{x^2}{2\ln2}
\]
在 \([0,1]\) 上凹。将其逐坐标应用于
\(P*Q=\sum_a Q(a)\tau_aP\)，得到
\[
\mathsf H(P*Q)-\mathsf H(P)
\ge
\frac1{4\ln2}
\sum_{a,c}Q(a)Q(c)\|\tau_aP-\tau_cP\|_2^2.
\]
取期望，利用 \(P,Q\) 的独立同分布性，将双重和按 \(u=a-c\) 合并，得到
\[
\Delta\ge\frac1{4\ln2}
\sum_{u\in G}r_u\,\mathbb E\|\tau_uP-P\|_2^2.
\]
再用 \(\|v\|_1^2\le |G|\|v\|_2^2\) 和 Jensen 不等式，右端各平方范数的期望至少为 \(4d_u^2/|G|\)，从而
\[
\sum_{a\in G}r_a d_a^2\le |G|(\ln2)\Delta.
\tag{41}
\]

取 \(\kappa>0\)，令
\[
M=\langle a:d_a\le\kappa\rangle.
\]
这是一个加法子群；由于 \(q\) 为素数，它也是 \(\mathbb F_q\)-线性子空间。

由平移不变性及三角不等式，
\[
d_{a+c}\le d_a+d_c,\qquad d_{-a}=d_a.
\]
在有限生成图上取不重复顶点的最短路径可知，对每个 \(a\in M\)，
\[
d_a\le(|G|-1)\kappa.
\tag{42}
\]
另一方面，由式 (41)，
\[
\sum_{a\notin M}r_a
\le \frac{|G|(\ln2)\Delta}{\kappa^2}.
\tag{43}
\]

令
\[
\overline P=|M|^{-1}\sum_{a\in M}\tau_aP.
\]
它在每个 \(M\)-陪集上均匀，并保留原分布的各陪集质量。由式 (42)，
\[
\mathbb E\|P-\overline P\|_{\mathrm{TV}}
\le(|G|-1)\kappa.
\]

对每个侧信息值选取质量最大的陪集 \(C_Y\)。设原条件分布在各陪集上的质量为 \(p_C\)，则
\[
\|\overline P-\operatorname{Unif}(C_Y)\|_{\mathrm{TV}}
=1-\max_Cp_C
\le1-\sum_Cp_C^2.
\]
最后一个量的期望恰好是条件独立的两个字母之差不属于 \(M\) 的概率，即式 (43) 左端。

因此
\[
\mathbb E\|P-\operatorname{Unif}(C_Y)\|_{\mathrm{TV}}
\le (|G|-1)\kappa+
\frac{|G|(\ln2)\Delta}{\kappa^2}.
\tag{44}
\]
当 \(\Delta>0\) 时取 \(\kappa=\Delta^{1/3}\)。当 \(\Delta=0\) 时，取所有 \(d_a=0\) 的元素生成的子群。此时 \(d_a\) 在 \(M\) 内为零，式 (41) 又使 \(r_a\) 在 \(M\) 外为零，故前述两项总变差误差均为零。

具体地，令
\[
\eta(u)=\min\{1,(|G|-1+|G|\ln2)u^{1/3}\},
\]
并令 \(\xi_G(v)\) 为至多 \(|G|\) 个字母的分布在总变差距离至多 \(v\) 时的最大熵差绝对值。有限概率单纯形的紧性给出 \(\xi_G(v)\to0\) 当 \(v\downarrow0\)。由式 (44)，总变差距离的期望至多为 \(\eta(\Delta)\)。商映射不增加此距离，且将所选陪集上的均匀分布送至一个点质量。在 \(\eta(\Delta)>0\) 时，以 \(\sqrt{\eta(\Delta)}\) 为阈值应用 Markov 不等式，得到
\[
\bigl|h-\log|M|\bigr|+\mathsf H(U+M\mid Y)
\le\omega_G(\Delta),
\tag{45}
\]
其中可取
\[
\omega_G(u)=2\xi_G(\sqrt{\eta(u)})
+2\sqrt{\eta(u)}\log|G|.
\]
该函数有界，\(\omega_G(0)=0\)，且在零点连续。
\]

现在递归使用上述二分变换。沿二叉树均匀选择一条路径，设深度 \(k\) 的条件熵和熵增量为 \(H_k,\Delta_k\)。下一步的熵等概率取
\[
H_k+\Delta_k,\qquad H_k-\Delta_k.
\]
故
\[
\mathbb E H_{k+1}^2-\mathbb E H_k^2
=\mathbb E\Delta_k^2.
\]
由于 \(0\le H_k\le\log|G|\)，
\[
\sum_{k\ge0}\mathbb E\Delta_k^2
\le(\log|G|)^2,
\]
从而 \(\mathbb E\Delta_k^2\to0\)。这蕴含 \(\Delta_k\) 依概率趋于零，由 \(\omega_G\) 有界且在零点连续，\(\mathbb E\omega_G(\Delta_k)\to0\)。结合式 (45)，深度 \(k\) 的全部叶子上的平均误差趋于零。

最后说明这个递归确实对应一个作用在 \(b\) 份上的可逆线性变换。对 \(2b\) 个输入先逐对形成和与第二个字母，再分别对全部和组成的序列、全部第二字母组成的序列递归应用 \(R_b\)，并把前者的输出全部排在后者之前。更一般地，若原输入还带有逐份侧信息，则上半部分面对的是 \(b\) 份独立的第一子问题。处理下半部分时，已知全部原侧信息及全部和的变换值；由于 \(R_b\) 可逆，这与已知全部原侧信息及逐对的和等价，恰是 \(b\) 份独立的第二子问题所带的侧信息。对子问题递归归纳，就得到各叶子在实际输出顺序下的条件分布；最外层取平凡侧信息即可。

从 \(R_1=I\) 起即构造出所需 \(R_b\)。各叶子的式 (45) 相加给出式 (39)。证毕。

这个证明只需要弱极化，不需要错误概率以特定速度趋于零。

### 4.2 构造逐行仿射的带符号目标

固定原命题中的 \(n\)。记
\[
G=B^n/A^n,\qquad
\lambda:B^n\to G
\]
为商映射。

设 \(T\) 是 \(\mathscr Q(A,B)^{\otimes n}\) 中任意单位张量。由于不同陪集的指示张量两两正交且平方范数均为 \(|A|^n\)，存在唯一的单位复振幅向量 \((\psi_u)_{u\in G}\)，使
\[
T=|A|^{-n/2}\sum_{z\in B^n}\psi_{\lambda(z)}|z\rangle.
\tag{46}
\]
这里没有任何逻辑腿之间或份之间的乘积假设。

令 \(U\) 的分布为
\[
\Pr(U=u)=|\psi_u|^2.
\]
应用引理 6，得到 \(R_b,M_i,h_i,e_i\)。

在每个物理点上，对 \(b\) 个块的对应字母分别应用同一个 \(R_b\)。这是一个物理点局部的基置换，记为 \(\mathscr L_b\)。定义
\[
T_b=\mathscr L_b(T^{\otimes b}).
\]
具体地，物理行词的变换为 \(z'_i=\sum_{j=1}^b(R_b)_{ij}z_j\)，同时保持 \((B^n)^b\) 和 \((A^n)^b\)，且
\[
\lambda(z'_i)=\sum_{j=1}^b(R_b)_{ij}\lambda(z_j).
\]
所以在 \(T_b\) 的系数模平方分布下，逻辑商变量的联合分布恰为 \((U'_1,\ldots,U'_b)\) 的分布。这里使用的是基置换，没有将不同物理词的振幅相加。

对 \(i=1,\ldots,b\)，令
\[
K_i=\lambda^{-1}(M_i)\le B^n.
\tag{47}
\]
于是
\[
A^n\le K_i\le B^n,\qquad
\dim K_i=n\dim A+\dim M_i.
\]

我们要构造一个集合 \(\mathcal D_b\subseteq(B^n)^b\)，使第 \(i\) 行在给定前面各行后是 \(K_i\) 的一个仿射陪集，但陪集偏移可以是前缀的任意函数。

具体地，对每个 \(i\) 及每个逻辑前缀 \(v\in G^{i-1}\)，选择一个陪集
\[
C_{i,v}\in G/M_i.
\]
定义
\[
\mathcal D_b=
\left\{(z_1,\ldots,z_b):
\lambda(z_i)\in C_{i,(\lambda(z_1),\ldots,\lambda(z_{i-1}))}
\text{ 对所有 }i
\right\}.
\tag{48}
\]
所有 \(z_i\) 要求属于 \(B^n\)。

无论这些陪集如何选择，每个可行的前 \(i-1\) 行都有恰好 \(|K_i|=|A|^n|M_i|\) 种第 \(i\) 行延拓，因为指定陪集在 \(\lambda\) 下的原像是 \(K_i\) 的一个仿射陪集。因此
\[
|\mathcal D_b|=\prod_{i=1}^b |K_i|.
\tag{49}
\]

**引理 7（次指数损失的带符号目标）。** 陪集可以选成使得存在一个支集为 \(\mathcal D_b\)、系数为 \(\pm1\) 的张量 \(Y_b\)，满足
\[
\frac{|\langle Y_b,T_b\rangle|^2}{\|Y_b\|_F^2\|T_b\|_F^2}
\ge2^{-o(b)}.
\tag{50}
\]
而且，对每个 \(i\) 任取一个使 \(\pi_{I_i}:K_i\to\mathbb F_q^{I_i}\) 为双射的标量坐标集 \(I_i\)，则 \(\coprod_i I_i\) 同时是 \(\mathcal D_b\) 与线性参考码
\[
K^{(b)}=K_1\oplus\cdots\oplus K_b
\tag{51}
\]
的满双射信息集。这里的直和是不同坐标行上的线性空间直和；只断言上述逐行选取的信息集是两者共用的，不要求两者的全部信息集族相等。

**证明。** 先随机选择式 (48) 的陪集。对每个有正概率的前缀，按照
\[
\mathcal L(U'_i+M_i\mid U'_{<i}=v)
\]
独立抽取相应陪集。零概率前缀任意指定。

写
\[
P_z=|(T_b)_z|^2,\qquad
r_z=\Pr(z\in\mathcal D_b).
\]
对 \(P_z>0\) 的词，沿该词经过的每个逻辑前缀都有正概率，对应的实际陪集也有正条件概率。不同的表项独立抽取，故 \(r_z>0\)，且
\[
r_z=\prod_i
\Pr\bigl(U'_i+M_i=\lambda(z_i)+M_i
\mid U'_{<i}=\lambda(z_{<i})\bigr).
\]
所以
\[
\sum_{z:P_z>0} P_z\log r_z=-\sum_i e_i.
\tag{52}
\]

同时，式 (46) 表明给定逻辑标签后物理词在对应陪集上均匀。局部置换不改变整个概率分布的熵，故
\[
\mathsf H(P)=b\bigl(n\log|A|+\mathsf H(U)\bigr).
\tag{53}
\]
由引理 6 和熵的链式法则，
\[
\sum_i h_i=b\mathsf H(U).
\tag{54}
\]

现在计算随机目标支集在 \(T_b\) 上所捕获的绝对振幅：
\[
\begin{aligned}
\mathbb E_{\mathcal D_b}
\sum_{z\in\mathcal D_b}|(T_b)_z|
&=\sum_{P_z>0}\sqrt{P_z}\,r_z\\
&=\sum_{P_z>0}P_z\,
2^{\log r_z-\frac12\log P_z}\\
&\ge 2^{\frac12\mathsf H(P)-\sum_i e_i}.
\end{aligned}
\tag{55}
\]
最后一步是 Jensen 不等式，没有对原复振幅作正性假设。

由式 (47)、(49) 得
\[
\log|\mathcal D_b|=bn\log|A|+\sum_i\log|M_i|,
\]
因此存在一个固定的陪集选择，使
\[
\begin{aligned}
\frac{\sum_{z\in\mathcal D_b}|(T_b)_z|}
{\sqrt{|\mathcal D_b|}}
&\ge
2^{\,\frac12\sum_i(h_i-\log|M_i|)-\sum_i e_i}\\
&\ge 2^{-o(b)}.
\end{aligned}
\tag{56}
\]

对于复数振幅，仍然可以只选用实符号。事实上对任意有限复数列 \((a_z)\)，
\[
\max_{\epsilon_z\in\{\pm1\}}\left|\sum_z\epsilon_z a_z\right|
\ge\frac2\pi\sum_z|a_z|.
\tag{57}
\]
证明是对角度 \(\theta\) 平均
\(\sum_z|\operatorname{Re}(e^{i\theta}a_z)|\)，再对一个达到至少平均值的角度选择各项实部的符号。

将式 (57) 用于式 (56)，并取
\[
Y_b=\sum_{z\in\mathcal D_b}\epsilon_z|z\rangle
\]
即得式 (50)。更明确地，令
\[
s_b=\log(\pi/2)+\sum_{i=1}^b
\left(e_i+\frac12\bigl|h_i-\log|M_i|\bigr|\right).
\]
则 \(s_b\ge0\)，由式 (39) 有 \(s_b=o(b)\)，而式 (56)、(57) 给出
\[
\frac{|\langle Y_b,T_b\rangle|}{\|Y_b\|_F\|T_b\|_F}
\ge2^{-s_b}.
\]

最后，设每行选取一个 \(K_i\) 的信息集 \(I_i\)。对任意给定的全部信息集字母，第一行的陪集已固定，所以第一行唯一确定。由此知道第二行的陪集，第二行也唯一确定。继续归纳即可恢复所有行。

因每个仿射陪集在其线性空间的信息集上也满射，所以这不只是单射，而是到全部输入词的双射。线性参考码 (51) 显然有同一信息集。证毕。

**这里消除了逐陪集损失。** 选出的不是预先固定的单个逻辑词，而是一个允许陪集偏移依赖前缀的完整逐行信息集结构。其平方相关性的对数损失至多为 \(2s_b=o(b)\) 比特，而非按全部逻辑词计数所产生的 \(bn(\dim B-\dim A)\log q\) 比特；在第六节的 MDS 情形，后者为 \(bn\ell\log q\) 比特。

---

## 五、定理 1 的证明：先投影到整个码空间，再作统一比较

### 5.1 极化目标的几何通量

固定 \(n\)、\(A,B\)、物理位置和单位码空间张量 \(T\)。

用全部非零位置差对应的直线 \(g\cdot(x_i-x_j)=0\) 划分方向。若没有非零位置差，所有非零张量的价格、\(W(S)\) 和 \(a(A,B)\) 均为零，定理 1 直接成立。否则令不同直线数为 \(d\ge1\)，它只依赖于原物理位置，与 \(b\) 和各行参考码无关。

对第 \(i\) 行的线性子空间 \(K_i\le E^n\)，按物理投影从高到低排列全部 \(mn\) 条标量端口，同点端口用固定顺序破除并列。每次恰在投影维数增加 \(1\) 时选中该端口，得到信息集 \(I_{i,g}\)。

由于每个字母是一维有限域标量，每次维数增量是 \(0\) 或 \(1\)，选中端口的坐标泛函构成 \(K_i^*\) 的一组基。因此该信息集确实给出满双射。

令
\[
I_g^{(b)}=\coprod_{i=1}^b I_{i,g}.
\]
由引理 7，它同时是 \(\mathcal D_b\) 和 \(K^{(b)}\) 的信息集。

由子群投影顺序公式 `prop:greedy` 和引理 2，
\[
\begin{aligned}
F_b
&:=w\int\sum_{j\in I_g^{(b)}}g\cdot x_j\,d\sigma(g)\\
&=\sum_{i=1}^b\Phi(T_{K_i})\\
&\ge bn\,a(A,B).
\end{aligned}
\tag{58}
\]
第一行中的 \(x_j\) 按每条标量端口的物理位置理解。

这里的等式只计算线性参考码的价格。对于带符号、一般非线性的 \(Y_b\)，后面使用的是定理 5，而不是子群公式。

### 5.2 码空间投影是局部酉算子的平均

对 \(a\in A^n\) 定义物理基平移
\[
\mathcal X_a|z\rangle=|z+a\rangle.
\]
对 \(v\in(B^n)^\perp\) 定义物理相位
\[
\mathcal Z_v|z\rangle
=\exp\left(\frac{2\pi i}{q}\,v\cdot z\right)|z\rangle.
\]
这里 \(v\cdot z\) 是 \(E^n\) 上的标准有限域点积，指数中的域元素取其模 \(q\) 的整数代表。两个算子都是按物理点分解的酉算子。

令 \(a,v\) 分别在 \(A^n,(B^n)^\perp\) 中独立均匀取值。先平均 \(\mathcal Z_v\)，由字符正交性及 \(((B^n)^\perp)^\perp=B^n\)，平均消去 \(B^n\) 外的全部基向量。再平均 \(\mathcal X_a\)，得到
\[
\mathbb E_{a,v}\mathcal X_a\mathcal Z_v|z\rangle
=\mathbf1_{z\in B^n}\frac1{|A|^n}
\sum_{a\in A^n}|z+a\rangle.
\]
这正是到各归一化陪集指示向量所张成空间的正交投影。因此
\[
\boxed{\displaystyle
\mathbb E_{a,v}\mathcal X_a\mathcal Z_v
=\Pi_{A,B}^{\otimes n}.
}
\tag{59}
\]

注意式 (59) 的右侧是整个码空间投影，不是某个码字张量的秩一投影。

给定定理中的 \(X\)，令
\[
\Pi=\Pi_{A,B}^{\otimes n},\qquad
X_0=\frac{X}{\|\Pi X\|_F},\qquad
T=\Pi X_0.
\]
于是
\[
\|T\|_F=1,\qquad \|X_0\|_F^2=p^{-1}.
\]

固定任意 \(\varepsilon>0\)。在 \(b\) 个块上独立地做式 (59) 的随机操作，每个样本作用于 \(X_0^{\otimes b}\)，其期望为 \(T^{\otimes b}\)，平方范数恒为 \(p^{-b}\)。

取
\[
L_b=\left\lceil 2^{2\varepsilon b}p^{-b}\right\rceil
\]
个独立样本求算术平均，记所得随机张量为 \(Z_b\)。由 Hilbert 空间方差恒等式，
\[
\mathbb E\|Z_b-T^{\otimes b}\|_F^2
=\frac{p^{-b}-1}{L_b}
\le2^{-2\varepsilon b}.
\]
故存在一个确定的平均 \(Z_b\)，使
\[
\|Z_b-T^{\otimes b}\|_F\le2^{-\varepsilon b}.
\tag{60}
\]

由于 \(2^{-\varepsilon b}<1=\|T^{\otimes b}\|_F\)，所选 \(Z_b\) 非零。每个样本由 \(X^{\otimes b}\) 经过局部可逆操作和非零缩放得到。在尚未引入任何编码叶子的原物理点集 \(S\) 上使用式 (3)、(4)，得到
\[
\begin{aligned}
\Phi(Z_b)
&\le b\Phi(X)+W(S)\log L_b\\
&\le b\Phi(X)+W(S)\left[
b\log(1/p)+2\varepsilon b+1
\right].
\end{aligned}
\tag{61}
\]

这一步给出了最终所需的精确宽度系数 \(W(S)\)。后面的较大辅助位置宽度只乘以 \(o(b)\) 的损失。

### 5.3 相关性在极化变换后仍然足够大

沿 \(b=2^k\) 取放大份数。对 \(T^{\otimes b}\) 使用第四节的极化变换 \(\mathscr L_b\)，并令
\[
\widetilde Z_b=\mathscr L_b Z_b.
\]
因为 \(\mathscr L_b\) 是局部可逆且保持范数的基置换，所以
\[
\Phi(\widetilde Z_b)=\Phi(Z_b),\qquad
\|\widetilde Z_b-T_b\|_F\le2^{-\varepsilon b}.
\]

由引理 7，可以选择 \(Y_b\) 及该引理证明中的 \(s_b=o(b)\)，使
\[
\frac{|\langle Y_b,T_b\rangle|}{\|Y_b\|_F}
\ge2^{-s_b}.
\]
故对充分大的 \(b\)，
\[
\begin{aligned}
\sqrt{f_b}
&:=\frac{|\langle Y_b,\widetilde Z_b\rangle|}
{\|Y_b\|_F\|\widetilde Z_b\|_F}\\
&\ge
\frac{2^{-s_b}-2^{-\varepsilon b}}
{1+2^{-\varepsilon b}}
\ge2^{-s_b-2}>0,
\end{aligned}
\]
其中最后一步使用了固定 \(\varepsilon>0\) 下最终有 \(\varepsilon b\ge s_b+1\)。于是 \(0\le\log(1/f_b)\le2s_b+4\)，并且
\[
\log(1/f_b)=o(b).
\tag{62}
\]

这正是只需弱极化而不需强极化的原因。

### 5.4 完成不等式

固定方向高度参数 \(L>0\)。对每个充分大的 \(b\)，将定理 5 用于 \(Y_b,\widetilde Z_b\)，共同信息集取第 5.1 节的 \(I_g^{(b)}\)，线性参考码取式 (51)。其通量满足式 (58)，标量端口总数为 \(bmn\)，方向安排仍是原物理点所确定的固定安排。因此
\[
\begin{aligned}
\Phi(\widetilde Z_b)
&\ge F_b-wbmn\rho_L-2dL\log(1/f_b)\\
&\ge bn\,a(A,B)-wbmn\rho_L-o_L(b).
\end{aligned}
\tag{63}
\]

与式 (61) 比较，除以 \(b\)，然后沿 \(b=2^k\to\infty\)，得到
\[
\Phi(X)+W(S)\bigl(\log(1/p)+2\varepsilon\bigr)
\ge n\,a(A,B)-wmn\rho_L.
\]
先令 \(L\to\infty\)，使 \(\rho_L\to0\)，再令 \(\varepsilon\downarrow0\)，即得
\[
\Phi(X)+W(S)\log(1/p)\ge n\,a(A,B).
\]

所有极限顺序在这里都很重要：

- 位于引理 3 内的格盒极限先对固定的有限目标完成；
- 推论 4 的幂极限在该引理已经成立后使用；
- 对每个固定 \(L,\varepsilon,n,X\)，之后才令极化块长 \(b\to\infty\)；
- 不需要格盒维数、探针数或极化误差对这些参数一致。

最后，有限域上的中间子空间只有有限多个，故存在达到 \(a(A,B)\) 的 \(K_*\)。张量 \(T_{K_*}^{\otimes n}\) 属于码空间，具有 \(p=1\)，并且
\[
\Phi(T_{K_*}^{\otimes n})=n\,a(A,B).
\]
因此式 (2) 也成立。定理 1 证毕。

---

## 六、应用于题中的 MDS 编码，并计算 \(h_*\)

现在取整数参数
\[
t\ge2,\qquad \ell\ge3\text{ 为奇数},\qquad
m=2t+\ell,\qquad q\ge m+\ell\text{ 为素数}.
\]

令 \(C\le\mathbb F_q^\ell\times\mathbb F_q^m\) 是线性 \([m+\ell,t+\ell]\) MDS 码，即在任意 \(t+\ell\) 个坐标上的投影都是双射。将前 \(\ell\) 条逻辑腿置于同一个内部收缩点，将余下 \(m\) 条物理腿分别置于严格凸平面多边形的顶点 \(x_1,\ldots,x_m\)，记 \(S=\{x_1,\ldots,x_m\}\)。定义
\[
B=\{b:\exists u,\ (u,b)\in C\},\qquad
A=\{b:(0,b)\in C\}.
\tag{64}
\]

### 6.1 码空间的识别

由 MDS 性质，任意 \(t+\ell\) 个坐标给出全部 \(t+\ell\) 个自由字母的双射描述。

因为 \(m\ge t+\ell\)，物理投影在 \(C\) 上单射，所以每个 \(b\in B\) 唯一确定其逻辑词。记此线性映射为
\[
\lambda_0:B\longrightarrow\mathbb F_q^\ell.
\]
它满射，核为 \(A\)。而且

- \(B\) 是 \([m,t+\ell]\) MDS 码；
- \(A\) 是 \([m,t]\) MDS 码；
- 每个逻辑词对应恰好 \(q^t\) 个物理词。

第二条来自固定全部 \(\ell\) 个逻辑字母为零，再任意指定 \(t\) 个物理字母。

因此
\[
V|u\rangle=q^{-t/2}T_{\lambda_0^{-1}(u)}
\]
的各列归一且两两正交，从而
\[
V^\dagger V=I,\qquad VV^\dagger=\Pi_{A,B}.
\tag{65}
\]
这也核对了 \(q^{-t/2}\) 的归一化。作为复线性等距映射，\(V:\mathbb C^{\mathbb F_q^\ell}\to\mathbb C^E\) 的像是 \(\mathscr Q(A,B)\)。在共同内部点同时收缩全部 \(n\ell\) 条逻辑腿，可以指定任意联合逻辑振幅，所得物理张量恰好遍历 \(\operatorname{im}V^{\otimes n}=\mathscr Q(A,B)^{\otimes n}\)。收缩后内部点不再携带非平凡输出腿。

每个逻辑线性子空间 \(M\le\mathbb F_q^\ell\) 给出
\[
D_M=\lambda_0^{-1}(M).
\]
反过来，每个 \(A\le K\le B\) 都唯一写成这种形式，取 \(M=\lambda_0(K)\) 即可。因此
\[
h_*=\min_M\Phi(T_{D_M})=a(A,B).
\tag{66}
\]

对任意整数 \(n\ge1\) 和任意非零 \(X\in(\mathbb C^E)^{\otimes n}\)，记
\[
p_n=\frac{\|(VV^\dagger)^{\otimes n}X\|_F^2}{\|X\|_F^2}.
\]
若 \(p_n>0\)，将式 (65)、(66) 代入定理 1，直接得到
\[
\boxed{\displaystyle
\mathcal P_2(X)+W(S)\log_2(1/p_n)\ge nh_*.
}
\tag{67}
\]

### 6.2 每个切割上的精确有限域计算

对 \(I\subseteq[m]\)，记
\[
E_I=\{z\in\mathbb F_q^m:z_j=0\text{ 对所有 }j\notin I\},
\]
并定义逻辑子空间
\[
L_I=\lambda_0(B\cap E_I)\le\mathbb F_q^\ell.
\tag{68}
\]

由两个 MDS 码的缩短维数公式，
\[
\dim(B\cap E_I)=(|I|-t)_+,
\qquad
\dim(A\cap E_I)=(|I|-t-\ell)_+.
\tag{69}
\]
例如第一式是
\[
\dim B-\dim\pi_{I^c}B
=t+\ell-\min(t+\ell,m-|I|).
\]
所以
\[
\dim L_I=(|I|-t)_+-(|I|-t-\ell)_+.
\tag{70}
\]
特别地，
\[
\dim L_I+\dim L_{I^c}=\ell.
\tag{71}
\]
注意式 (71) 只是维数之和，**不意味着** \(L_I\) 与 \(L_{I^c}\) 一定互补。

给定 \(M\le\mathbb F_q^\ell\)，记 \(\mu=\dim M\)。有
\[
\dim D_M=t+\mu
\]
和如下缩短维数公式。事实上，\(\lambda_0\) 在 \(D_M\cap E_I\) 上的像恰为 \(M\cap L_I\)，核恰为 \(A\cap E_I\)，故由式 (69) 得
\[
\dim(D_M\cap E_I)
=(|I|-t-\ell)_+
+\dim(M\cap L_I).
\tag{72}
\]
由子群切割秩公式，
\[
\log r_{T_{D_M}}(I)=w\,c_I(M),
\]
其中
\[
\begin{aligned}
c_I(M)
&=\dim D_M-\dim(D_M\cap E_I)
-\dim(D_M\cap E_{I^c})\\
&=\boxed{\min(t,|I|,m-|I|)
+\mu-\dim(M\cap L_I)-\dim(M\cap L_{I^c}).}
\end{aligned}
\tag{73}
\]

这里用到了恒等式
\[
t-(|I|-t-\ell)_+-(|I^c|-t-\ell)_+
=\min(t,|I|,m-|I|).
\]
若 \(|I|\le t\)，则 \(L_I=0\)、\(L_{I^c}=\mathbb F_q^\ell\)，故式 (73) 中与 \(M\) 有关的三项相消；对 \(|I^c|\le t\) 同理。因此所有较小侧大小至多为 \(t\) 的切割，其秩指数都恒为较小侧的大小。不同逻辑子空间的价格差只能来自两侧均大于 \(t\) 的切割。

### 6.3 严格凸多边形上的闭式权重

将物理坐标与多边形顶点同步按循环顺序编号，令 \(x_{m+1}=x_1\)。写
\[
d_{ij}=\|x_i-x_j\|.
\]
对 \(1\le i<j\le m\)，定义
\[
I_{ij}=\{i+1,\ldots,j\},
\]
和
\[
\boxed{\displaystyle
\lambda_{ij}
=\frac{d_{i,j}+d_{i+1,j+1}-d_{i,j+1}-d_{i+1,j}}2.
}
\tag{74}
\]

这些是无向切割 \(I_{ij}\mid I_{ij}^c\) 的高斯切割权重。

证明如下。一般直线切割严格凸多边形时，选中的顶点形成一个循环连续区间；除去空切割、全切割，两个变号间隙唯一确定这个无向切割。

先按 `thm:code-cut` 的测度定义无向切割权重 \(\gamma_{ij}\)，即
\[
\gamma_{ij}
=\frac12\int_{\mathbb S^1}\int_{\mathbb R}
\mathbf1_{\{I_x(g,s)\in\{I_{ij},I_{ij}^c\}\}}\,ds\,d\sigma(g).
\tag{75}
\]
对任意两个顶点 \(x_a,x_b\)，相应的分离阈值区间长度为
\(\left|g\cdot(x_a-x_b)\right|\)。由于
\[
\frac12\int|g\cdot(x_a-x_b)|\,d\sigma(g)
=d_{ab},
\]
故
\[
d_{ab}=\sum_{i<j}\gamma_{ij}
\left|\mathbf1_{a\in I_{ij}}-\mathbf1_{b\in I_{ij}}\right|.
\tag{76}
\]

对任意一个循环区间切割，用 \(\epsilon_a\in\{0,1\}\) 表示顶点 \(a\) 所在侧。这个切割在距离组合
\[
d_{i,j}+d_{i+1,j+1}-d_{i,j+1}-d_{i+1,j}
\]
中的系数是
\[
2(\epsilon_i-\epsilon_{i+1})(\epsilon_{j+1}-\epsilon_j).
\]
一个非平凡循环区间恰好有两个变号间隙，因此这个系数仅在间隙为 \(i,j\) 时为 \(2\)，其余均为零。

代入式 (76) 即证 \(\gamma_{ij}=\lambda_{ij}\)。

由式 (75)，各权重非负。几乎处处，每个非平凡阈值切割恰计入一个无向区间切割，故
\[
\sum_{i<j}\gamma_{ij}
=\frac12\int\left(\max_a g\cdot x_a-\min_a g\cdot x_a\right)d\sigma(g)
=W(S).
\]
另一方面，将式 (76) 对全部相邻顶点对求和，每个非平凡区间恰分离两条多边形边的端点，故周长等于 \(2\sum_{i<j}\gamma_{ij}\)。于是
\[
\lambda_{ij}\ge0,\qquad
\sum_{i<j}\lambda_{ij}=W(S)
=\frac12\operatorname{per}(\operatorname{conv}S).
\tag{77}
\]

### 6.4 \(h_*\) 的有限计算公式

将式 (73)、(74) 代入子群切割公式，得到完全有限的表达式：
\[
\boxed{
\begin{aligned}
\frac{h_*}{\log_2 q}
=\min_{M\le\mathbb F_q^\ell}
\sum_{1\le i<j\le m}\lambda_{ij}
\big[&
\min(t,j-i,m-j+i)+\dim M\\
&-\dim(M\cap L_{I_{ij}})
-\dim(M\cap L_{I_{ij}^c})
\big].
\end{aligned}}
\tag{78}
\]

等价地，定义
\[
h_0=(\log_2q)
\sum_{i<j}\lambda_{ij}\min(t,j-i,m-j+i),
\tag{79}
\]
则
\[
\boxed{
\begin{aligned}
h_*=h_0-(\log_2q)\max_{M\le\mathbb F_q^\ell}
\Big\{
&\sum_{i<j}\lambda_{ij}
\big[\dim(M\cap L_{I_{ij}})
+\dim(M\cap L_{I_{ij}^c})\big]\\
&-W(S)\dim M
\Big\}.
\end{aligned}}
\tag{80}
\]

式 (78) 或式 (80) 不再涉及任何谱点、连续高斯积分或未知张量优化。

精确计算时，只需：

1. 由 \(C\) 的生成矩阵求出 \(B,\lambda_0\)；
2. 对每个循环区间及其补集，解物理坐标在区间外为零的线性方程组，得到式 (68) 的 \(L_I\)；
3. 用式 (74) 计算几何权重；
4. 按唯一的行最简阶梯形基遍历有限个 \(M\)，计算交维数并取最小值。

这是一个有限精确判据；必须对同一个 \(M\) 累计所有切割的贡献后再作优化，不能逐切割独立取极小。未声称该遍历在 \(\ell\) 上具有多项式时间复杂度。若顶点坐标为实代数数，各距离及去掉公共正因子 \(\log q\) 后的候选值均为实代数数，可以精确比较；若顶点为一般实数，式 (78) 应理解为含有限个实距离及有限次比较的精确表达式，不预设任意实数的有限编码。

### 6.5 取等

若 \(M_*\) 达到式 (78) 的最小值，则
\[
V\left(|M_*|^{-1/2}\sum_{u\in M_*}|u\rangle\right)
=|D_{M_*}|^{-1/2}T_{D_{M_*}}.
\]
故对每个 \(n\)，取
\[
X_n=T_{D_{M_*}}^{\otimes n}
\]
即有
\[
p_n=1,\qquad
\mathcal P_2(X_n)=nh_*.
\tag{81}
\]

所以题中的基准确实可取等，并且不仅是单份最优，也是任意份数下的整个码空间最低价格。

---

## 七、独立交叉验证：在 \(p_n=1\) 时，每个普通谱系统都满足下界

上面的完整投影界使用了边界通量引理。对精确码空间的情形，还可以给出一条不同的验证路线，并得到更强的量词。

**定理 8。** 对任意整张平面上的普通复谱系统 \(H\)，任意
\[
0\ne T\in\mathscr Q(A,B)^{\otimes n}
\]
均有
\[
\boxed{H(T)\ge n\,a(A,B).}
\tag{82}
\]

本节仍使用引理 2 和第四节的极化构造，但不使用模谱平坦、探针或边界通量引理。额外使用 [A] 附录 A 的 `eq:recession` 及 [E] 的 `lem:submod`（共同标签复制），后者在 [A] 中也写作 `eq:code-copy`。具体地，对任意固定的整平面普通系统 \(H\)、非零张量 \(D\) 和等长的两组摆放列表 \(x,y\)，有
\[
H(D;x+y)\le H(D;x)+\limsup_{a\to\infty}\frac{H(D;ay)}a.
\]
这是对该系统的联合凸性和连续性的应用：将 \(x+y\) 写成 \(ax/(a-1)\) 与 \(ay\) 按 \(1-1/a,1/a\) 的凸组合再取极限，不必假定 \(H(D;ay)=aH(D;y)\)。若同一 \(q\) 值基标签已在非空点集 \(P\) 的每一点可读，向 \(y_0\) 添加其副本的价格增量至多为
\[
w\bigl(W(P\cup\{y_0\})-W(P)\bigr).
\]
该复制规则允许张量还带有其他寄存器。下文沿用 [A] 的 `eq:chamber-increment` 的方向局部化方法，但不把任意 \(T\) 当作子群码，也不对它调用子群码的精确挤出等式。

### 7.1 获得大支集的共同可读子集

令
\[
D=|\operatorname{supp}T|,\qquad h=\log D.
\]
先以非零标量将 \(T\) 归一化，这不改变 \(H(T)\) 或其支集。令 \(F=\{u\in G:\psi_u\ne0\}\)，在式 (46) 的逻辑非零支集 \(F\) 上取**均匀分布**，而不再使用原振幅的平方分布。此时 \(D=|A|^n|F|\)，且逻辑词均匀、再在相应物理陪集内均匀，恰好给出 \(\operatorname{supp}T\) 上的均匀分布。

对这个逻辑均匀分布执行引理 6 和式 (48) 的随机陪集构造。记变换后的 \(T^{\otimes b}\) 为 \(\widehat T_b\)，其支集为 \(\mathcal E_b\)，大小为 \(D^b\)。由于变换是基置换，所得物理词的均匀分布为 \(\operatorname{Unif}(\mathcal E_b)\)；在本节应用式 (52) 时，\(P_z\) 取这一分布，而不是 \(\widehat T_b\) 的系数模平方。

式 (52) 和 Jensen 不等式现在给出
\[
\begin{aligned}
\mathbb E|\mathcal E_b\cap\mathcal D_b|
&=D^b\,\mathbb E_{z\sim\operatorname{Unif}(\mathcal E_b)}r_z\\
&\ge D^b\,2^{-\sum_i e_i}
=2^{bh-o(b)}.
\end{aligned}
\]
故可固定一个集合
\[
\mathcal E'_b=\mathcal E_b\cap\mathcal D_b
\]
满足
\[
\log|\mathcal E'_b|=bh-o(b).
\tag{83}
\]
它是 \(\mathcal D_b\) 的子集，所以在第 5.1 节所取的每个 \(I_g^{(b)}\) 上投影单射，这里不要求满射。

设这些信息集大小为 \(r_b=\sum_i\dim K_i\)。由式 (39)、(47)、(54) 及 \(h=n\log|A|+\mathsf H(U)\)，有
\[
wr_b=bn\log|A|+\sum_i\log|M_i|
=bn\log|A|+\sum_i h_i+o(b),
\]
即
\[
wr_b=bh+o(b).
\tag{84}
\]
其通量 \(F_b\) 仍满足式 (58)。

### 7.2 利用远处标签复制恢复共同对角

取一个由方向安排法向量生成的中心对称有限带状多胞体
\[
Z=\sum_a[-v_a,v_a],
\]
必要时增加两个独立方向并细化腔室，使 \(Z\) 具有非空内部。放大 \(Z\)，使其支撑函数满足
\[
h_Z(g)>\max_i |g\cdot x_i|,
\qquad g\in\mathbb S^1.
\]
令 \(\mathcal V\) 为其顶点集。对一般方向，暴露顶点为 \(\sum_a\operatorname{sgn}(g\cdot v_a)v_a\)。不同开腔室的符号选择至少有一处不同，在其中一个腔室内取方向时，另一个选择至少在一条生成线段上严格次优，故所得顶点不同。反过来，每个顶点的法锥内都有一般方向。这样得到开腔室与顶点的对应，记对应于 \(v\) 的腔室为 \(\Gamma_v\)。这里的方向安排由第 5.1 节的固定安排细化而来，\(Z,\mathcal V\) 均与 \(b\) 无关。

对实数 \(R\ge1\)，把 \(\widehat T_b\) 的每个标量字母 \(j\) 同时复制到所有
\[
x_j+R\mathcal V
\]
的位置。记所得张量为 \(Q_{b,R}\)。

首先有
\[
H(Q_{b,R})
\le bH(T)+R\,W(Z)\,bh.
\tag{85}
\]
理由是：先将 \(Q_{b,R}\) 看作由标号 \((j,v)\) 给定的同一个系数数组，其中每个原词的系数保持不变，在各 \(v\) 的寄存器中重复记录该词。将其摆放列表拆成 \((x_j)_{j,v}\) 与 \((Rv)_{j,v}\)。前一摆放的价格是 \(bH(T)\)，因为同点基复制和在相应支集上删去副本都是局部线性限制，而 \(\mathscr L_b\) 局部可逆。在仅取位移的摆放 \((aRv)_{j,v}\) 上，每个顶点都持有整个支集词。对使用的基向量重新标号，并在一个顶点上消去各词的非零系数，即得到大小 \(D^b\) 的共同对角；逆变换也可在各点局部完成。故该摆放的价格恰为 \(aR\,W(Z)\,bh\)。代入本节开头的 `eq:recession` 即得式 (85)。

由 \(h_Z(g)>\max_i|g\cdot x_i|\) 和 \(R\ge1\)，对所有单位方向均有 \(g\cdot(-x_j)<Rh_Z(g)\)，所以 \(0\in x_j+RZ\)。共同标签复制规则允许将每个标量字母从 \(x_j+R\mathcal V\) 再复制到原点而不增加价格。原点现在持有整个词，可以通过一个局部线性映射：

- 删除 \(\mathcal E'_b\) 外的项；
- 将保留项各自的非零振幅改成 \(1\)。

这是精确限制，不涉及对算子范数的控制。

对每个顶点 \(v\)，设对应腔室的信息集为 \(I_v=I_g^{(b)}\)（\(g\in\Gamma_v\)）。将 \(j\in I_v\) 的字母复制到 \((R+1)v\)。每次调用复制规则时，都只标记原有的 \(x_j+R\mathcal V\) 上的副本；此前为其他顶点添加的副本可以作为额外寄存器保留。若目标位置已有副本则局部复制即可。每比特的价格增量至多为
\[
D_{v,R}(x_j)=
W\big((x_j+R\mathcal V)\cup\{(R+1)v\}\big)-RW(Z).
\]
每个顶点现已获得足以唯一确定 \(\mathcal E'_b\) 中整个词的字母。由投影单射，可在该点将出现的输入基词逐一映至相应的完整词标签，并任意线性延拓到其余基向量。对不用的旧寄存器施加将各基向量都送至 \(1\) 的线性泛函。由于保留项的系数已改成 \(1\)，所得张量恰为大小 \(|\mathcal E'_b|\) 的共同对角。

故
\[
(R+1)W(Z)\log|\mathcal E'_b|
\le bH(T)+RW(Z)bh
+w\sum_v\sum_{j\in I_v}D_{v,R}(x_j).
\tag{86}
\]

### 7.3 取极限

由支撑函数表达式，
\[
D_{v,R}(x)
=\int
\big[R(g\cdot v-h_Z(g))+g\cdot(v-x)\big]_+\,d\sigma(g).
\]
在暴露 \(v\) 的腔室 \(\Gamma_v\) 内，首项为零；在其他开腔室内首项趋于负无穷。被积函数由固定的 \(\|v-x\|\) 控制，所以
\[
D_{v,R}(x)\longrightarrow
\int_{\Gamma_v}(h_Z(g)-g\cdot x)\,d\sigma(g).
\tag{87}
\]
由于实际 \(x\) 和 \(v\) 各只取固定有限多个值，收敛误差可以统一记为 \(\eta_R\to0\)。

因此
\[
w\sum_v\sum_{j\in I_v}D_{v,R}(x_j)
=
wr_bW(Z)-F_b+O(b\eta_R),
\tag{88}
\]
其中常数只依赖于固定的 \(m,n,q,Z\)。

将式 (88) 代入式 (86) 并移项，得到
\[
bH(T)\ge F_b+
W(Z)\left[(R+1)\log|\mathcal E'_b|-Rbh-wr_b\right]
-O(b\eta_R).
\]
由式 (83)、(84)，方括号对每个固定 \(R\) 为 \(o_R(b)\)。再由式 (58) 的 \(F_b\ge bn\,a(A,B)\)，除以 \(b\)，固定 \(R\) 先令 \(b=2^k\to\infty\)，得到
\[
H(T)\ge n\,a(A,B)-O(\eta_R).
\]
再令 \(R\to\infty\)，证得式 (82)。

这条验证路线说明：精确码空间下界并非依赖于为不同张量选择不同最优谱系统。它实际上对每个普通整平面谱系统都成立。

但它不能直接替代第五节的投影论证，因为这里在原点删除支集和倒置振幅的操作对非零误差并不稳定。

---

## 八、边界情形、误用反例与可复核的有限例

### 8.1 什么时候两个端点逻辑态已经最优

取 \(M=0\) 和 \(M=\mathbb F_q^\ell\)，由式 (71)、(73)、(79) 得
\[
\Phi(T_A)=\Phi(T_B)=h_0.
\]
若对每个具有正几何权重的区间切割都有
\[
L_I\cap L_{I^c}=0,
\tag{89}
\]
则由维数之和可知它们互补。此时对任意 \(M\)，
\[
\dim(M\cap L_I)+\dim(M\cap L_{I^c})\le\dim M.
\]
代入式 (80)，立即得到 \(h_*=h_0\)。

更一般地，两个端点已经最优的充要条件是：对所有 \(M\le\mathbb F_q^\ell\)，
\[
\sum_{i<j}\lambda_{ij}
\left[
\dim(M\cap L_{I_{ij}})
+\dim(M\cap L_{I_{ij}^c})
\right]\le W(S)\dim M.
\tag{90}
\]

确实，式 (80) 中被最大化的表达式在 \(M=0\) 和 \(M=\mathbb F_q^\ell\) 处均为零，故最大值为零当且仅当式 (90) 对每个 \(M\) 成立。条件 (89) 是充分条件，但并非 MDS 性质自动保证的条件。

### 8.2 一个手工可核验的反例：\(h_*\) 不一定等于端点价格

以下例子反驳的是简化猜想 \(h_*=h_0\)，**不是**原命题。

取
\[
t=2,\qquad \ell=3,\qquad m=7,\qquad q=13.
\]
在 \(\mathbb F_{13}\) 上取次数小于 \(5\) 的多项式评价码。十个评价点如下：

- 逻辑点：\(z^3=12\) 的三个根；
- 前三个物理点 \(I\)：\(z^3=1\) 的三个根；
- 其余四个物理点 \(I^c\)：\(z^3=8\) 的三个根及 \(0\)。

三个根集分别可以写成
\[
\{12,10,4\},\qquad \{1,3,9\},\qquad \{2,6,5\}.
\]
可直接核对：\(1,3,9\) 是三个不同的三次单位根，将这一集合分别乘以 \(-1\) 和 \(2\) 就得到另两个根集。三个三次幂值不同，故根集互不相交，连同 \(0\) 共十点。次数小于 \(5\) 的多项式由任意五个不同评价点上的值唯一确定，因而得到线性 \([10,5]\) MDS 码。以下按所列顺序编号物理评价点，\(0\) 为第七个。

考虑两个次数至多 \(4\) 的多项式
\[
f(z)=z(z^3-8),\qquad
g(z)=z(z^3-1).
\]
\(f\) 在物理集合 \(I^c\) 上为零，\(g\) 在物理集合 \(I\) 上为零。二者在逻辑点的取值分别为
\[
4z,\qquad 11z.
\]
因此若 \(U\) 表示逻辑评价向量 \((z)_{z^3=12}\) 所张成的直线，则
\[
U\subseteq L_I\cap L_{I^c}.
\]
由式 (70)，\(\dim L_I=1,\dim L_{I^c}=2\)，故 \(U=L_I\)。

代入式 (73)，
\[
c_I(0)=c_I(\mathbb F_{13}^3)=2,\qquad
c_I(U)=2+1-1-1=1.
\tag{91}
\]

现在将七个物理点放在单位圆上，循环角坐标取为
\[
-\eta,\ 0,\ \eta,\ 
\pi-\eta,\ \pi-\eta/3,\ \pi+\eta/3,\ \pi+\eta,
\qquad \eta=\frac1{100}.
\]
这些点在单位圆上互异并按循环次序排列，构成严格凸七边形。主切割 \(I\mid I^c\) 对应 \(I_{3,7}=I^c\)。由所列角度，\(d_{3,7}=d_{4,1}=2\)，\(d_{3,1}=d_{4,7}=2\sin\eta\)，故式 (74) 给出
\[
\lambda=2-2\sin\eta.
\]
由单位圆的弦长公式，七边形的半周长为
\[
W(S)=2\sin(\eta/2)+3\sin(\eta/3)+2\cos\eta
\le2+2\eta.
\]
因而由式 (77)，其余全部切割的权重之和至多为
\[
2\eta+2\sin\eta\le4\eta.
\]

任意七方 \(q\) 元张量的切割秩指数至多为较小一侧的字母数，即至多为 \(3\)。因此
\[
\frac{\Phi(T_{D_U})}{\log 13}
\le\lambda+12\eta,
\qquad
\frac{h_0}{\log 13}\ge2\lambda.
\]
因为 \(\lambda-12\eta\ge2-14\eta=1.86>0\)，得到
\[
h_*\le\Phi(T_{D_U})<h_0.
\tag{92}
\]

还可以在这个有限例中直接确定极小者。令 \(M'=L_{I^c}\)。在 \(I\) 上消失的次数至多为 \(4\) 的多项式为 \((z^3-1)(a+bz)\)，故 \(M'\) 是逻辑评价向量 \(1,z\) 所张成的平面。由 \(L_I=U\subset M'\) 和式 (73)，
\[
c_I(M)=2+\dim M-\dim(M\cap M')-\mathbf1_{\{U\le M\}}.
\]
因此 \(c_I(M)=1\) 当且仅当 \(U\le M\le M'\)，即 \(M=U\) 或 \(M=M'\)。其他 \(M\) 仅主切割就贡献至少 \(2\lambda\log 13\)，严格大于 \(\Phi(T_{D_U})\)。

这两个候选的价格也可直接核对。记 \(\operatorname{ev}\) 为在七个物理评价点取值；在逻辑点上 \(z^3=-1\)，所以
\[
D_U=\operatorname{ev}\langle z,z^3+1,z^4\rangle,\qquad
D_{M'}=\operatorname{ev}\langle1,z,z^3,z^4\rangle.
\]
取有限域对角矩阵 \(J_0=\operatorname{diag}(3,3,3,1,1,1,7)\)。有
\[
D_{M'}=(J_0D_U)^\perp.
\]
事实上，两组生成多项式的乘积中，正次数且次数不是 \(3\) 的倍数的单项式在各三元根集上的和均为零，在 \(0\) 处也为零。余下只需核对 \(z^3+1\) 与 \(z^3(z^3+1)\) 的加权和，分别为
\[
18+27+7=52,\qquad 18+216=234,
\]
均在 \(\mathbb F_{13}\) 中为零。再由两码维数之和为 \(3+4=7\) 即得对偶关系。对任意线性码 \(K\)，恒等式 \(\dim(K^\perp\cap E_J)=|J|-\dim\pi_JK\) 和子群切割秩公式表明 \(K,K^\perp\) 的各切割秩相同；非零坐标缩放也保持这些秩。因此
\[
h_*=\Phi(T_{D_U})=\Phi(T_{D_{M'}})<h_0.
\]
这说明保留对全部逻辑子空间 \(M\) 的优化是必要的，不能只验证固定逻辑基态和全均匀逻辑态。

### 8.3 投影惩罚的宽度系数不能统一缩小

取单份物理基向量
\[
X=|0,\ldots,0\rangle.
\]
它是非零简单张量，价格为零。由式 (59) 或归一化陪集基的投影公式，\(\Pi_{A,B}X=q^{-t}T_A\)，而 \(\|T_A\|_F^2=q^t\)，故
\[
p_1=\|\Pi_{A,B}X\|_F^2=q^{-t}.
\]
因此式 (67) 在这个测试上要求
\[
tW(S)\log q\ge h_*.
\]

事实上，若将 \(t\) 个顶点放在单位圆一个越来越短的圆弧上，将其余 \(m-t\) 个顶点放在对面越来越短的圆弧上，每个有限阶段仍保持严格凸，则由式 (74)：

- 分离这两个簇的切割权重趋于 \(2\)；
- 其余切割权重之和趋于 \(0\)；
- \(W(S)\to2\)。

固定码和参数，仅改变摆放。主切割的较小侧恰有 \(t\) 个点，由式 (73)，所有 \(M\) 都在该切割上具有指数 \(t\)。记该切割的权重为 \(\lambda_{\rm main}\)，则由其他切割秩指数非负以及 \(h_*\le h_0\)，
\[
t\lambda_{\rm main}\log q\le h_*\le h_0\le tW(S)\log q.
\]
由于 \(\lambda_{\rm main}/W(S)\to1\)，故
\[
\frac{h_*}{tW(S)\log q}\longrightarrow1.
\]
因此不存在一个对所有题设摆放统一有效的常数 \(c<1\)，可以把式 (67) 中的惩罚系数替换为 \(cW(S)\)。

### 8.4 退化情况与适用范围

- \(p_n=0\) 时，原问题没有要求有限下界，证明中也不进行除以零的归一化。
- \(p_n=1\) 时，正交投影性质等价于 \(X\) 已在完整码空间内；允许跨全部逻辑腿和全部份的任意联合振幅。
- 极化中出现 \(M_i=0\) 或 \(M_i=G\) 均合法，分别对应逐行目标中给定前缀后只保留一个逻辑字母或允许全部逻辑字母。有限块长下，这不意味着原条件分布已经严格确定或严格均匀；所需的是式 (39) 的总误差估计。
- 边界证明允许同点多腿、空信息集及全信息集。若 \(r=0\) 或 \(r=|J|\)，式 (10) 的通量为零，式 (12) 也可直接由非负性得到。正交分解只有一个非零项时不需要位置选择器；若有多个非零项，即使各项价格为零，也不能仅据此删除普通和的选择器开销。
- 素数条件在引理 6 中用于保证加法子群正是 \(\mathbb F_q\)-线性子空间。本文没有将该证明未经修改地推广到一般素数幂及其 \(\mathbb F_q\)-线性基准。
- 定理 1 对任意正整数 \(m\)、素数 \(q\)、嵌套线性子空间及平面摆放成立。第六节的参数 \(t\ge2\)、奇数 \(\ell\ge3\)、\(m=2t+\ell\)、素数 \(q\ge m+\ell\) 和严格凸性均在其适用范围内。域大小下界方便用不同评价点构造 MDS 码，严格凸性用于多边形切割的闭式权重；这些附加限制并非码空间投影界本身所必需。

---

## 九、证明来源与论证边界

除第 1.1 节所列 [E]、[A] 及第 4.1 节的极化背景外，相关格盒、编码和相关性比较构造见下列预印本：

- Z. Wang，*Coherent sums of pairwise resources for half-rate linear MDS tensors*，Hexagon 2612.04691v1，第 3 节引理 3 及第 4 节。
- X. Zhan，*Sharp link-dimension thresholds for coherent routing of quantum erasure codes*，Hexagon 2612.02102v2，引理 2.1 及附录 A。
- W. Bergamo，*Code tensors after contraction: Arithmetic circuits and low-rank terms across many cuts*，Hexagon 2612.08487v1（文首标作 Version 2），第 2.2 节及 Proposition 2.1 的正交分解。

各部分的依赖关系如下。

| 部分 | 使用性质 |
|---|---|
| 整平面谱价格、共同标签平均宽度 | [E]、[A] 的论文结果 |
| 子群切割秩、贪心投影增量公式 | [A] 附录 A 的论文结果 |
| 探针、统一网络界、二维模谱平坦及绝对小误差边界通量 | [A] 的论文结果 |
| 对偶校验、带符号格盒、按中心计数后求和 | 沿用 Wang、Zhan 及 [A] 的构造方法 |
| 最大值与最小值的分享编码、正交分解思路 | 沿用 Bergamo 第 2.2 节及 Proposition 2.1 的构造思路 |
| 任意共同信息集的正交估计及方向高度选择 | 第二、三节在本文中证明的推广 |
| 条件陪集极化与逐行仿射带符号目标 | 第四节在本文中证明，处理任意逻辑联合振幅 |
| 跨份旗标分解、整个码空间投影与上述目标的结合 | 第一、五节在本文中证明 |
| 有限多边形公式与具体反例 | 第六、八节的直接计算及手工核验 |

第二、三节给出了所需信息集比较的完整推导，不把上述专门码型的相关性定理直接用于任意码空间。第七节仅用普通谱几何和本文的有限维、极化论证验证精确码空间下界。这里不调用《Adelic comparison for tensors and Hodge filtrations》的地方泛函比较定理，也不将有限例的手工核算作为一般定理的证明或形式化认证。

**最终结论**是：在上述明确列出的论文结果下，式 (78) 给出单份基准 \(h_*\) 的有限精确计算；式 (67) 对每个整数 \(n\ge1\) 和每个满足 \(p_n>0\) 的非零同格式复张量 \(X\) 成立，并由式 (81) 的线性逻辑态张量幂达到等号。因此既不存在单个违反该不等式的实例，也不存在使右端超过左端且每份缺口一致为正的无界码族。