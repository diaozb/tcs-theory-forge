# 五环相位张量的全谱等价与无催化局部滤波的一致间隙

## 摘要

本文在复数域上比较五环相位态与其无相位稳定子标号码态，证明全普通谱相等与无催化局部滤波的一致间隙可以同时成立。间隙结论还可推广到同维、各单方约化满秩的任意有限阿贝尔子群码目标。在一般纯态的局部滤波刚性问题中，单方偏差采用平方根密度矩阵的 Hilbert–Schmidt 距离；若改用通常的迹范数偏差，则相应的维数无关线性估计不成立。

记
\[
X=\Gamma_N,\qquad Y=T_{L_N}.
\]
其中 \(\Gamma_N\) 是第 2 节定义的五环相位态，\(L_N\) 是其无相位稳定子标号群，具体见 (9)、(10)。对每个正偶数 \(N\)，本文证明：

1. 对每个普通五方张量谱点 \(\Phi\)，均有
   \[
   \boxed{\Phi(Y)=\Phi(X)^2.}
   \]
   特别地，\(\Phi(X^{\otimes8})=\Phi(Y^{\otimes4})\)。

2. 对每个整个欧氏平坦上的普通兼容谱价系统，以及任意五个位置 \(x_0,\ldots,x_4\)，有
   \[
   \boxed{
   H(X;x)=\log_2N\,
   W\bigl(\{x_i+x_j:0\le i<j\le4\}\bigr),\qquad
   H(Y;x)=2H(X;x).
   }
   \]
   这里 \(W\) 是归一化高斯平均宽度。此部分使用《Arithmetic tensor geometry》的阿贝尔子群码高斯切割公式，所需谱价公理及引证见第 4.1 节。

3. 对任意 \(m\ge1\)，令 \(D=N^m\)。若 \(T_C\) 是任意五方、每方维数为 \(D\)、各单方约化满秩的有限阿贝尔子群码态，则对任意逐方复线性映射 \(A_i:\mathbb C^D\to\mathbb C^D\)，只要输出非零，就有
   \[
   \boxed{
   \frac{|\langle T_C,(\bigotimes_i A_i)X^{\otimes m}\rangle|^2}
   {\|(\bigotimes_i A_i)X^{\otimes m}\|_2^2}
   \le 1-\frac1{100}.
   }
   \]
   特别地，取 \(m=8t\)、\(T_C=Y^{\otimes4t}\)，即得对所有正偶数 \(N\) 和正整数 \(t\) 一致的绝对常数 \(c=1/100\)。

4. 实际上，对正整数 \(a,b\)，无催化精确限制有如下完整判据：
   \[
   \boxed{
   X^{\otimes a}\ge Y^{\otimes b}
   \iff a\ge 2b+1,
   \qquad
   Y^{\otimes a}\ge X^{\otimes b}
   \iff 2a\ge b+1.
   }
   \]
   将“精确限制”换成“存在逐方线性映射，其输出非零且归一化后的平方保真度严格大于 \(99/100\)”，判据不变。

5. 对一般 \(k\ge2\) 方、每个两方约化均最大混合的纯态及逐方同维滤波，证明到固定源态局部酉轨道的维数无关线性估计。其关于方数 \(k\) 的全局及小误差区域幂次均有匹配下界。

除第 4 节欧氏计价部分明确引用的论文定理外，以下证明自足。第 13.3 节的有限核对不作为一般命题的证明。

---

# 1. 定义、操作模型与基本事实

## 1.1 张量限制及距离

所有量子态所属的向量空间均为正有限维复 Hilbert 空间。对单位纯态 \(\psi\) 和参与方集合 \(I\)，记
\[
\rho_I^\psi=\operatorname{tr}_{I^c}|\psi\rangle\langle\psi|.
\]
单方下标 \(\{i\}\) 简写为 \(i\)。向量使用欧氏范数 \(\|\cdot\|_2\)，矩阵使用 Frobenius 范数 \(\|A\|_F=(\operatorname{tr}A^*A)^{1/2}\) 和迹范数 \(\|A\|_1=\operatorname{tr}\sqrt{A^*A}\)。

写
\[
U\ge V
\]
表示存在逐方复线性映射 \(A_i\)，使
\[
(\bigotimes_i A_i)U=V.
\]
非零标量可以吸收到任一局部映射中。

张量积始终按原来的参与方分组。例如，五方态的 \(m\) 次幂是五方态，每方可以联合处理自己的 \(m\) 个寄存器。除非另有说明，不附加共享资源或催化剂，不允许跨方联合映射。一般限制中的局部映射可以是矩形矩阵，空幂表示各方均为一维的张量单位。

记 \(U\simeq_{\mathrm{LU}}V\) 表示逐方酉等价，允许一个整体相位。

对单位向量 \(\xi,\eta\)，定义
\[
F(\xi,\eta)=|\langle\xi,\eta\rangle|^2,
\qquad
\partial(\xi,\eta)
=\min_{|\lambda|=1}\|\xi-\lambda\eta\|_2.
\]
于是
\[
\partial(\xi,\eta)^2=2-2\sqrt{F(\xi,\eta)},
\tag{1}
\]
以及
\[
1-F(\xi,\eta)
=\partial(\xi,\eta)^2-\frac14\partial(\xi,\eta)^4.
\tag{2}
\]

定义到局部酉轨道的距离
\[
d_{\mathrm{LU}}(\xi,\psi)
=\min_{U_i\ {\rm unitary}}
\left\|\xi-(\bigotimes_iU_i)\psi\right\|_2.
\]
整体相位已经包含在局部酉选择中。局部酉群紧致，故最小值达到，且
\[
d_{\mathrm{LU}}(\xi,\psi)^2
=2-2\sqrt{\max_{U_i}F(\xi,(\bigotimes_iU_i)\psi)}.
\]
对相同格式的单位向量，调相距离满足三角不等式，特别有
\[
d_{\mathrm{LU}}(\eta,\psi)
\le\partial(\eta,\xi)+d_{\mathrm{LU}}(\xi,\psi).
\]

局部线性映射可以奇异，也不要求有统一的最小奇异值。将每个映射乘以适当小的非零标量即可使之成为收缩算子，不改变归一化输出。因此该模型允许任意小的非零成功概率。

若单位纯态 \(\psi\) 的每个单方约化均为相应维数的最大混合态，称其为 **1-uniform**。若其每个两方约化均最大混合，称其为 **2-uniform**。

对于 \(k\ge2\)，2-uniform 蕴含 1-uniform。

以下反复使用一个切割秩界。设单位向量 \(\xi,\eta\) 在某个切割上分别有施密特秩 \(r,s\)，且 \(\eta\) 的非零施密特系数相等。令 \(P,Q\) 分别为两者在该切割同一侧的约化支撑投影，则
\[
F(\xi,\eta)\le\|(P\otimes I)\eta\|_2^2
=\frac{\operatorname{tr}(PQ)}s
\le\min\{1,r/s\}.
\]
第一步因为 \((P\otimes I)\xi=\xi\)。若两者非零施密特谱都平坦，交换二者还得到 \(F\le\min\{r/s,s/r\}\)。这些界不要求两个支撑相同。逐方线性限制在每个切割上只是对系数矩阵作左右线性映射，因而不增加切割秩。

---

## 1.2 有限阿贝尔群上的 Pauli 标号

令 \(B\) 是有限阿贝尔群，采用加法记号，\(\widehat B\) 是其复单位圆值特征群。

在 \(\mathbb C[B]\) 上定义
\[
X(a)|x\rangle=|x+a\rangle,
\qquad
Z(\chi)|x\rangle=\chi(x)|x\rangle,
\]
以及
\[
W(a,\chi)=X(a)Z(\chi).
\]

无相位标号群是
\[
P(B)=B\oplus\widehat B.
\]
其交换因子为
\[
\Omega\bigl((a,\chi),(b,\eta)\bigr)
=\chi(b)\overline{\eta(a)}.
\tag{3}
\]
也就是说，
\[
W(u)W(v)=\Omega(u,v)W(v)W(u).
\]

这是非退化交替双特征。这里非退化表示
\[
\bigl[\forall v,\ \Omega(u,v)=1\bigr]\Longrightarrow u=0.
\]

需要用到以下两个有限群事实。

- 子群上的特征可以延拓到整个有限阿贝尔群。
- 对任意有限阿贝尔群 \(B\)，有 \(|\widehat B|=|B|\)，且特征分离点。

第一条可以直接证明：若已经在子群 \(H\) 上定义特征 \(\chi\)，取 \(a\notin H\)，令 \(r\) 是使 \(ra\in H\) 的最小正整数，选择一个满足
\[
z^r=\chi(ra)
\]
的单位复数 \(z\)，定义
\[
\widetilde\chi(h+ja)=\chi(h)z^j.
\]
最小性与根的选取保证定义无歧义。逐步扩张即可。每次恰有 \(r\) 种扩张，因此也得到特征群阶数公式；对非零循环子群先选取非平凡特征再延拓，即得分离性。

令 \(d=|B|\)。在归一化 Hilbert–Schmidt 内积
\[
\langle A,B\rangle_d=\frac1d\operatorname{tr}(A^*B)
\]
下，所有 \(W(u)\) 构成算子空间的一组标准正交基。因为非零平移的迹为零，而非平凡特征在全群上的和为零。

多方情形令
\[
B=\prod_{i=1}^kB_i,\qquad
P=\bigoplus_{i=1}^kP(B_i),
\]
使用逐方交换因子的乘积作为 \(\Omega\)。

---

## 1.3 稳定子态及其约化

本文的纯 Pauli 稳定子态 \(\psi\) 具有一个无相位标号子群 \(M\le P\)，以及相位选择
\[
S(w)=\alpha(w)W(w),\qquad w\in M,
\]
使得 \(w\mapsto S(w)\) 是群同态，所有 \(S(w)\) 固定 \(\psi\)，共同固定空间为一维。

记
\[
d_I=\prod_{i\in I}|B_i|,
\qquad
M[I]=\{w\in M:\operatorname{supp}w\subseteq I\}.
\]
这里 \(\pi_i\) 表示第 \(i\) 方的坐标投影，\(\operatorname{supp}w=\{i:\pi_iw\ne0\}\)，\(W(w)=\bigotimes_iW_i(\pi_iw)\)，且 \(|\alpha(w)|=1\)。当 \(w\in M[I]\) 时，写 \(S(w)=S_I(w)\otimes I_{I^c}\)，将全部标量相位计入 \(S_I(w)\)。对标号子群使用正交补记号
\[
M^\perp=\{u\in P:\Omega(u,w)=1\ \text{对所有 }w\in M\}.
\]

**引理 1（稳定子秩公式）。** 有
\[
|M|=|B|,\qquad M=M^\perp,
\]
并且
\[
\rho_I^\psi
=\frac1{d_I}\sum_{w\in M[I]}S_I(w),
\qquad
\operatorname{rank}\rho_I^\psi=\frac{d_I}{|M[I]|}.
\tag{4}
\]
所有非零特征值相等。

**证明。**

群平均
\[
\frac1{|M|}\sum_{w\in M}S(w)
\]
是共同固定空间的正交投影。除恒等标号以外的项迹为零，故投影的迹为 \(|B|/|M|\)。固定空间一维，得到 \(|M|=|B|\)。

稳定子彼此交换，因此 \(M\subseteq M^\perp\)。非退化性和特征延拓给出
\[
|M^\perp|=\frac{|P|}{|M|}=|B|,
\]
故二者相等。若某个 \(W(u)\) 以 \(\psi\) 为本征向量，则将它与任意 \(S(w)\) 的交换关系作用在 \(\psi\) 上，得到 \(\Omega(u,w)=1\)。因而 \(u\in M^\perp=M\)，这也证明了无相位稳定子标号群的唯一性。

对纯态投影取偏迹，只有支撑包含于 \(I\) 的标号保留下来，得到 (4) 中的第一式。右侧又是子群平均投影乘以 \(|M[I]|/d_I\)，从而得到秩及平坦非零谱。证毕。

特别地，
\[
\rho_I^\psi=I/d_I
\iff
M[I]=\{0\}.
\tag{5}
\]

---

## 1.4 子群码态

对于有限阿贝尔群 \(B_i\) 及子群
\[
C\le\prod_iB_i,
\]
定义归一化子群码态
\[
T_C=\frac1{\sqrt{|C|}}\sum_{c\in C}\bigotimes_i|c_i\rangle.
\tag{6}
\]
其 Pauli 稳定子标号群为
\[
M_C=C\oplus C^\perp,
\tag{7}
\]
其中 \(C^\perp\) 表示在 \(C\) 上取值恒为 \(1\) 的特征群。

事实上，\(C\) 中的平移置换求和项，\(C^\perp\) 中的相位作用恒为一；二者形成阶数
\[
|C||C^\perp|=|B|
\]
的交换稳定子群。这里 \(W(c,\chi)W(c',\chi')=W(c+c',\chi\chi')\)，因为 \(\chi(c')=1\)。由引理 1 证明中的群平均迹计算，共同固定空间的维数为 \(|B|/(|C||C^\perp|)=1\)。

因此：

> 子群码态如果单方约化满秩，则该约化必为最大混合态，而不只是某个满秩密度矩阵。

这个结论是第一项推广中满秩假设的作用所在。

---

# 2. 五环态与稳定子标号码

以下用 \(\mathbb Z/5\mathbb Z\) 标记五个参与方。令
\[
R=\mathbb Z/N\mathbb Z,\qquad
\omega_N=e^{2\pi i/N},
\]
并令 \(G\) 是五环的邻接矩阵，即
\[
(Gx)_i=x_{i-1}+x_{i+1}.
\]
写
\[
Q(x)=\sum_{i=0}^4x_ix_{i+1}.
\]
则
\[
X=\Gamma_N=N^{-5/2}\sum_{x\in R^5}\omega_N^{Q(x)}|x\rangle.
\]

注意
\[
Q(x+a)-Q(x)-Q(a)=x^{\mathsf T}Ga.
\tag{8}
\]
该式在偶数模数下仍成立，不涉及除以二。

利用标准点积识别 \(R^5\) 与其对偶群。由 (8)，
\[
\omega_N^{Q(a)}X(a)Z(Ga)
\]
固定 \(\Gamma_N\)，其标号群为
\[
\boxed{
L_N=\{(a,Ga):a\in R^5\}.
}
\tag{9}
\]
事实上，记上述带相位算符为 \(S(a)\)，则由 (8) 有 \(S(a)S(b)=S(a+b)\)。标号群的阶数为 \(N^5\)，由群平均迹计算及引理 1，已给出全部稳定子标号。

因此
\[
Y=T_{L_N}
=N^{-5/2}\sum_{a\in R^5}
\bigotimes_{i=0}^4|a_i,a_{i-1}+a_{i+1}\rangle.
\tag{10}
\]

对于 \(X^{\otimes m}\)，其中 \(m\) 为正整数，按五方分组，令
\[
A=R^m,\qquad D=N^m.
\]
在每方以 \(z\mapsto(x\mapsto\omega_N^{z^{\mathsf T}x})\) 识别 \(A\) 与其对偶群。每方标号群为 \(A\oplus A\)，交换因子为
\[
\Omega((x,z),(x',z'))
=\omega_N^{z^{\mathsf T}x'-{z'}^{\mathsf T}x}.
\tag{11}
\]
全局稳定子标号群为
\[
M=\left\{\bigl(x_i,x_{i-1}+x_{i+1}\bigr)_{i=0}^4:
x_i\in A\right\}.
\tag{12}
\]

## 2.1 两方约化与三方稳定子

**引理 2。** 对所有 \(N\ge2,m\ge1\)，五方态 \(X^{\otimes m}\) 是 2-uniform。并且对连续三元组
\[
J_i=\{i-1,i,i+1\},
\]
有
\[
M[J_i]
=\{(Z_{i-1}(u),X_i(u),Z_{i+1}(u)):u\in A\},
\tag{13}
\]
其中右侧用算符名称表示相应的无相位标号。

**证明。**

若一个标号支撑包含于某至多两点的集合，则 \(x\) 在该集合外为零。

- 对相邻两点 \(i,i+1\)，外部点 \(i-1,i+2\) 的相位标号分别迫使 \(x_i,x_{i+1}\) 为零。
- 对不相邻两点 \(i,i+2\)，外部点 \(i-1,i+3\) 分别迫使 \(x_i,x_{i+2}\) 为零。

故没有非零标号支撑在至多两方上。由 (5)，所有两方约化最大混合。

若支撑包含于 \(J_i\)，则外部点 \(i-2,i+2\) 的平移标号为零，其相位标号分别迫使 \(x_{i-1}=x_{i+1}=0\)。只剩 \(x_i=u\) 自由，这就是 (13)。证毕。

于是对任意 \(S\subseteq\{0,\ldots,4\}\)，定义
\[
s(S)=\min\{|S|,5-|S|\},
\]
有
\[
\boxed{r_X(S)=N^{s(S)}.}
\tag{14}
\]

这里 \(r_T(S)\) 表示张量在 \(S\mid S^c\) 切割上的矩阵秩；对非零张量的平凡切割约定秩为一。

---

# 3. 一个精确的稳定子催化恒等式

本节首先证明一个适用于任意有限阿贝尔 Pauli 稳定子纯态的结果。

## 3.1 二次相位正规形

设 \(T\) 是字母群 \(B=\prod_iB_i\) 上的纯稳定子态，稳定子标号为 \(M\)。令
\[
C=\pi_BM,\qquad
K=\{\chi:(0,\chi)\in M\}.
\]
由交换性有 \(K\subseteq C^\perp\)。两者阶数均为 \(|B|/|C|\)，故
\[
K=C^\perp.
\]

取一个非零振幅所在的字 \(s\)。纯相位稳定子说明任意支撑字 \(x\) 满足 \(\chi(x-s)=1\) 对所有 \(\chi\in C^\perp\) 成立。由于 \(B/C\) 的特征分离点，必有 \(x-s\in C\)。反之，每个 \(a\in C\) 都是某个稳定子的平移标号，故支撑包含整个 \(s+C\)，并且振幅等模。

逐方平移 \(-s\) 共轭每个 Weyl 算符时只改变标量相位，不改变 \(M\)。作此平移和整体调相之后，可以写成
\[
T=|C|^{-1/2}\sum_{x\in C}q(x)|x\rangle,
\qquad |q(x)|=1,\quad q(0)=1.
\tag{15}
\]

若 \((a,\chi)\in M\)，稳定性给出
\[
q(x+a)=q(a)q(x)\chi(x),\qquad x\in C.
\]
因此
\[
b(a,x)=\frac{q(a+x)}{q(a)q(x)}
\tag{16}
\]
是对称双特征，而且
\[
M=\{(a,\chi):a\in C,\ \chi|_C=b(a,\cdot)\}.
\tag{17}
\]

具体地，固定 \(a\) 后，(16) 等于任一相应 \(\chi\) 在 \(C\) 上的限制，因而是第二个变量的特征；对称性给出第一个变量的特征性。具有该限制的全部特征构成一个 \(C^\perp\) 陪集，正是 \(M\) 在 \(a\) 上的纤维，故 (17) 是等号。

这也独立给出了 Bermejo-Vega 与 Van den Nest（arXiv:1210.3637，**Normal Form of a Stabilizer State**）中所需的正规形部分，不使用其算法性结论。以下 \(T_M\) 表示以 \(B_i\oplus\widehat B_i\) 为各方字母群、以 \(M\) 为码的 (6) 式归一化态；\(\overline T\) 表示在指定计算基中逐项取复共轭。对 \(T\) 作正规形变换时，对 \(\overline T\) 相应地作共轭的局部酉变换即可。

---

## 3.2 三份态的变量替换

**引理 3（共轭配对的催化恒等式）。** 在上述记号下，
\[
\boxed{T\otimes T\otimes\overline T
\simeq_{\mathrm{LU}}T\otimes T_M.}
\tag{18}
\]

**证明。**

在三个寄存器上作如下可逆变量替换，将旧变量写成
\[
z+x,\qquad z+y,\qquad z+x+y.
\]
其逆变换为
\[
z=r+s-t,\qquad x=t-s,\qquad y=t-r.
\]
所以这是整可逆变换，在任意有限阿贝尔群上成立；它逐方实现，并将 \(C^3\) 双射到自身。

由二次相位恒等式，
\[
q(z+x)q(z+y)\overline{q(z+x+y)}
=q(z)\overline{b(x,y)}.
\tag{19}
\]
因此变换后的态为
\[
|C|^{-3/2}\sum_{z,x,y\in C}
q(z)\overline{b(x,y)}|z,x,y\rangle.
\]

对第三个寄存器逐方施行傅里叶变换
\[
|y\rangle\longmapsto
|B|^{-1/2}\sum_{\chi\in\widehat B}\chi(y)|\chi\rangle.
\]
特征正交性给出
\[
\sum_{y\in C}\overline{b(x,y)}\chi(y)
=
\begin{cases}
|C|,&\chi|_C=b(x,\cdot),\\
0,&\text{否则}.
\end{cases}
\]
由 (17)，得到
\[
\frac1{\sqrt{|C||B|}}
\sum_{\substack{z\in C\\(x,\chi)\in M}}
q(z)|z,x,\chi\rangle
=T\otimes T_M.
\]

归一化正确，因为 \(|M|=|B|\)。所有变换均为逐方酉，且没有使用 \(2^{-1}\)。证毕。

---

## 3.3 四份态的共轭反转

**引理 4。** 对任意上述稳定子纯态，
\[
\boxed{T^{\otimes4}\simeq_{\mathrm{LU}}\overline T^{\otimes4}.}
\tag{20}
\]

**证明。**

设 \(E\) 是 \(B\) 的指数。若 \(E=1\)，结论平凡。

先证明存在整数 \(a,b,c,d\)，使
\[
a^2+b^2+c^2+d^2\equiv-1\pmod E.
\tag{21}
\]

对于奇素数 \(p\)，模 \(p\) 的平方集合和负一减去平方的集合均有 \((p+1)/2\) 个元素，必有交点。因此 \(-1\) 模 \(p\) 可表为两个平方和，且至少一个分量非零。通过改变这个分量的下一位，可以逐级提升到任意 \(p\) 的幂。

对于 \(2\) 的幂，先用
\[
2^2+1^2+1^2+1^2=7\equiv-1\pmod8.
\]
若已经得到模 \(2^\ell\) 的解，\(\ell\ge3\)，将一个奇数分量 \(u\) 改成 \(u+2^{\ell-1}h\)，其平方模 \(2^{\ell+1}\) 改变 \(2^\ell uh\)。选择 \(h\in\{0,1\}\) 即可提升一位。

最后用中国剩余定理逐分量合并。

考虑整数矩阵
\[
M_0=
\begin{pmatrix}
a&-b&-c&-d\\
b&a&-d&c\\
c&d&a&-b\\
d&-c&b&a
\end{pmatrix}.
\]
直接相乘得到
\[
M_0^{\mathsf T}M_0
=(a^2+b^2+c^2+d^2)I_4
\equiv-I_4\pmod E.
\tag{22}
\]
故 \(M_0\) 在 \(B^4\) 上的逆为 \(-M_0^{\mathsf T}\)，因为 \(E\) 消去 \(B\) 的每个元素，且左逆在有限集合上也是右逆。矩阵及其逆均由整数线性组合给出，故也保持 \(C^4\)。以下将旧变量 \(M_0x\) 送到新变量 \(x\)。对 (16) 的双特征有 \(b(x,y)^E=b(Ex,y)=1\)，所以 (22) 可以用于极化的指数，而不需要假设 \(q(x)^E=1\)。

设
\[
q_4(x)=\prod_{j=1}^4q(x_j),
\quad
b_4(x,y)=\prod_{j=1}^4b(x_j,y_j).
\]
由双特征性和 (22)，
\[
b_4(M_0x,M_0y)=\overline{b_4(x,y)}.
\]
于是
\[
x\longmapsto q_4(M_0x)q_4(x)
\]
的极化恒为一，是 \(C^4\) 上的特征。

将此特征延拓到 \(B^4\)，再分解成各方特征的乘积，通过局部对角酉消去，剩余相位恰为 \(\overline{q_4(x)}\)。

变量替换和相位校正都是逐方酉操作。证毕。

对五环态而言，证明更直接：\(M_0\) 同时作用在各顶点的四份坐标上，(22) 将每条边的点积直接变为其相反数，不需要最后的特征校正。

---

## 3.4 催化等价与普通谱相等

由引理 3、4，将八份 \(T\) 中的四份变为共轭态，再使用一份额外的 \(T\) 作为催化剂，连续进行四次 (18)，每次归还这份催化剂，得到
\[
\boxed{
T^{\otimes9}\simeq_{\mathrm{LU}}T\otimes T_M^{\otimes4}.
}
\tag{23}
\]

重复使用同一份催化剂，得到
\[
\boxed{
T^{\otimes(8t+1)}
\simeq_{\mathrm{LU}}
T\otimes T_M^{\otimes4t},
\qquad t\ge1.
}
\tag{24}
\]

在固定的至少两个参与方上，普通张量谱点 \(\Phi\) 是定义于这些参与方上所有有限格式复张量、取值于 \(\mathbb R_{\ge0}\) 的函数，满足以下公理。这里全方直和指每个参与方都为各个加数使用分离的局部坐标块，\(1\) 表示张量单位。

- 逐方线性限制单调；
- 张量积乘法；
- 全方直和加法；
- \(\Phi(0)=0,\ \Phi(1)=1\)。

非零张量可通过坐标收缩限制到单位张量，故 \(\Phi(T)\ge1\)。逐方可逆变换保持谱值。于是由 (23)，
\[
\Phi(T)^9=\Phi(T)\Phi(T_M)^4.
\]
在正实数中消去 \(\Phi(T)\)，取正四次根，得到
\[
\boxed{\Phi(T_M)=\Phi(T)^2.}
\tag{25}
\]

特别地，
\[
\Phi(\Gamma_N^{\otimes8})
=\Phi(T_{L_N}^{\otimes4}).
\]

**重要区别：** (25) 中消去的是正实数谱值，而不是在实际局部酉变换中消去催化剂。后者在本题的偶数模数情形恰恰不可能。

---

# 4. 全欧氏谱值的显式公式

## 4.1 使用的论文黑箱

把整个欧氏平坦识别为 \(\mathbb R^d\)。普通兼容谱价系统 \(H\) 同时为每个有限张量及其每个指标放置 \(x\) 赋值。同址指标合并，未使用的地点补一维因子。在每个正直径有限地点集 \(S\) 上，存在一个第 3.4 节意义下的普通谱点 \(\Phi_S\) 和尺度 \(\delta(S)>0\)，使
\[
H(T;x)=\delta(S)\log_2\Phi_S(T).
\]
扩大 \(S\) 不改变价格；单点上的非零张量价格为零，\(H(0)=-\infty\)。二值线的价格为其两端的欧氏距离。若
\[
\Delta_S(q)=\sum_{j=1}^q\bigotimes_{s\in S}e_j,
\]
则由全方直和加法，正直径时 \(\delta(S)=H(\Delta_S(2))\)。下面引用两个论文层结果。

**黑箱 A。** 《Euclidean geometry in the asymptotic spectrum of tensors》（2026 年 11 月 24 日版），定理 1.1 和 5.3。

整个欧氏平坦上的普通兼容谱价系统存在；其二值共享标签价格为归一化平均宽度
\[
W(S)=\sqrt{2\pi}\,\mathbb E_g\max_{x\in S}\langle g,x\rangle,
\]
其中 \(g\) 是位置所张成有限维实空间中的标准高斯向量。因而上述每个系统均有 \(\delta(S)=W(S)\)，且 \(H(\Delta_S(q))=W(S)\log_2q\)。共同平移不改变 \(W\)，因为它只给最大值加上一个均值为零的高斯变量。若位置属于更大的实 Hilbert 空间，可限制到包含它们的有限维线性子空间。

**黑箱 B。** 《Arithmetic tensor geometry》（2026 年 12 月 11 日版），附录 **The Gaussian cut formula for abelian codes** 中的 **Gaussian cut formula** 定理。

对有限阿贝尔群子群码 \(C\)，整个欧氏平坦上的每个普通兼容系统均满足
\[
H(T_C;x)=
\frac{\sqrt{2\pi}}2
\mathbb E_g\int_{\mathbb R}
\log_2r_{T_C}(S_{g,u})\,du,
\tag{26}
\]
其中
\[
S_{g,u}=\{j:\langle g,x_j\rangle>u\},
\qquad
r_{T_C}(S)=\frac{|\pi_SC||\pi_{S^c}C|}{|C|}.
\tag{27}
\]

本题满足其全部适用条件：

- 基域为 \(\mathbb C\)；
- \(L_N\) 是有限阿贝尔群乘积的子群；
- 使用的是整个欧氏平坦上的兼容普通谱系统；
- 同址指标按论文规定合并；
- 归一化因子是非零标量，不改变普通谱值；
- 没有将该公式预设为任意张量的计价公理。

以下其余部分是对黑箱的直接应用及本文证明的催化恒等式的推论。

---

## 4.2 从标号码转移到稳定子态

对任一固定的非平凡切割，矩阵秩在张量积下相乘、在逐方可逆变换下保持。由 (23)，
\[
r_{T_M}(S)=r_T(S)^2.
\tag{28}
\]

也可以独立核对：
\[
r_{T_M}(S)=\frac{|M|}{|M[S]||M[S^c]|}
\]
由 (27) 和投影核的阶数公式得到；再使用 (4) 及纯态两侧约化秩相等，即得 (28)。

平凡切割的两边秩都为一，故 (28) 对所有切割成立。另一方面，在每一个固定的欧氏兼容系统中，对 (23) 的各份态使用相同的指标放置 \(x\)。即使有指标同址，原逐方酉的相应张量积仍是合并后的局部酉。由价格对非零张量积的加法性，
\[
9H(T;x)=H(T;x)+4H(T_M;x).
\]
因此
\[
H(T_M;x)=2H(T;x).
\]
结合 (26)，得到一般稳定子纯态的公式
\[
\boxed{
H(T;x)=\frac{\sqrt{2\pi}}2
\mathbb E_g\int_{\mathbb R}
\log_2 r_T(S_{g,u})\,du.
}
\tag{29}
\]

这里的推导只适用于已经通过 (23) 与子群码建立联系的稳定子态，不是一般张量的切秩积分定理。

---

## 4.3 五环的化简

由 (14)、(28)，
\[
r_X(S)=N^{s(S)},\qquad
r_Y(S)=N^{2s(S)}.
\tag{30}
\]
特别地，\(Y\) 也是 2-uniform，局部维数为 \(N^2\)。

固定 \(g\)，将五个投影值按降序排列：
\[
u_1\ge u_2\ge u_3\ge u_4\ge u_5.
\]
那么
\[
\begin{aligned}
\int_{\mathbb R}s(S_{g,u})\,du
&=(u_1-u_2)+2(u_2-u_3)\\
&\quad+2(u_3-u_4)+(u_4-u_5)\\
&=u_1+u_2-u_4-u_5.
\end{aligned}
\tag{31}
\]
投影相等时相应区间长度为零，无需额外假定一般位置。

利用 \(g\) 与 \(-g\) 同分布，
\[
\mathbb E_g(u_1+u_2-u_4-u_5)
=2\mathbb E_g(u_1+u_2).
\]
而
\[
u_1+u_2=\max_{i<j}\langle g,x_i+x_j\rangle.
\]
令
\[
S^{(2)}=\{x_i+x_j:0\le i<j\le4\}.
\]
由此得到
\[
\boxed{
\begin{aligned}
H(X;x)&=W(S^{(2)})\log_2N,\\
H(Y;x)&=2W(S^{(2)})\log_2N,\\
H(X^{\otimes8t};x)
&=H(Y^{\otimes4t};x)
=8tW(S^{(2)})\log_2N.
\end{aligned}}
\tag{32}
\]

令 \(S=\{x_0,\ldots,x_4\}\) 为不同位置组成的集合。若 \(S\) 的直径为正，则该系统在 \(S\) 上的归一化谱点对合并同址指标后的张量满足
\[
\Phi_S(X^{\otimes8t})
=\Phi_S(Y^{\otimes4t})
=N^{\,8tW(S^{(2)})/W(S)}.
\tag{33}
\]

若所有位置重合，则两种非零张量的价格均为零，不使用含 \(W(S)^{-1}\) 的表达式。

由于 (32) 对每个系统逐一成立，其上确界、下确界及概率平均也取这个共同值。这里没有交换一般张量的上确界与乘积运算。

---

# 5. 核心概率定理：两两独立分布的乘积倾斜刚性

这一节与张量谱理论无关。

对于概率分布 \(p,q\)，采用不带 \(1/\sqrt2\) 因子的 Hellinger 距离
\[
h(p,q)=\left(\sum_z(\sqrt{p(z)}-\sqrt{q(z)})^2\right)^{1/2}.
\tag{34}
\]

对有限随机核 \(K(y\mid z)\)，记 \((Kp)(y)=\sum_z K(y\mid z)p(z)\)。由 Cauchy 不等式，
\[
\sqrt{(Kp)(y)(Kq)(y)}
\ge\sum_z K(y\mid z)\sqrt{p(z)q(z)}.
\]
对 \(y\) 求和并使用 \(h(p,q)^2=2-2\sum_z\sqrt{p(z)q(z)}\)，可知随机重标及取边缘均不增加 Hellinger 距离。

## 5.1 定理陈述

**定理 5（维数无关的乘积倾斜估计）。**

设 \(k\ge1\) 为整数，\(p\) 是有限非空集合的乘积 \(\prod_{i=1}^k\mathcal X_i\) 上的概率分布，其坐标两两独立，即 \(p_{ij}=p_i\otimes p_j\) 对所有 \(i\ne j\) 成立。下标表示相应坐标边缘。令
\[
q(z)=\frac{p(z)\prod_{i=1}^k w_i(z_i)}
{\mathbb E_p\prod_{i=1}^kw_i},
\tag{35}
\]
其中 \(w_i:\mathcal X_i\to[0,\infty)\) 为有限值函数，分母严格为正。允许 \(p\) 有结构零，且不要求 \(q\) 的坐标两两独立。

令 \(r\) 是任意满足 \(r_i=p_i\) 的联合概率分布。这里不要求 \(r\) 支撑于 \(p\) 的支撑。

记
\[
H_0=h(p,q),\qquad
D_h^2=\sum_i h(p_i,q_i)^2,\qquad
d=h(q,r),
\]
以及
\[
k_*=\max\{k,5\},\qquad
\epsilon=\min\left\{d,\frac52D_h\right\}.
\]

则
\[
\boxed{
H_0\le \frac{35\sqrt2}{18}k_*\epsilon.
}
\tag{36}
\]

更强地，若
\[
\epsilon<\frac{18}{35k_*},
\]
则
\[
\boxed{
H_0\le\sqrt{\frac{5k_*}{3}}\,\epsilon.
}
\tag{37}
\]

对于 \(k_*=5\)，即 \(1\le k\le5\)，还有以下数值加强：
\[
\boxed{
\epsilon\le\frac1{\sqrt{99}}
\quad\Longrightarrow\quad
H_0\le\frac1{\sqrt{15}}.
}
\tag{38}
\]

特别地，取 \(r=p\) 或直接使用 \(D_h\) 一侧，可以得到
\[
H_0\le\frac{175\sqrt2}{36}k_*D_h.
\tag{39}
\]
而对任意相同单方边缘的 \(r\)，有
\[
H_0\le\frac{35\sqrt2}{18}k_*d.
\tag{40}
\]

下面给出证明。证明采用中心化截断，并利用倾斜分布的归一化来控制低尾，因而不需要预先控制对数权重的大小。

---

## 5.2 连续的中心化截断

先假设所有权重严格为正。若 \(k<5\)，给 \(p,q,r\) 同时添加 \(5-k\) 个单字母坐标，附加权重均为一，不改变任何距离及两两独立性。以下把补齐后的方数仍记作 \(k\)，故 \(k\ge5\)。

本节对数采用自然对数。记第 \(i\) 个坐标随机变量为 \(z_i\)，写
\[
c=-\ln\mathbb E_p\prod_iw_i,\qquad
t_i=\ln w_i,\qquad
R=c+\sum_i t_i(z_i).
\]
这样 \(R\) 在整个乘积集上有定义，在 \(p\) 的支撑上等于 \(\ln(q/p)\)。下面的参数 \(\tau\) 只改变检验函数，始终不改变 \(q,r\) 及 \(\epsilon\)。

令
\[
a=\frac6k.
\]

对 \(0\le\tau\le1\)，为每个坐标选择 \(\mu_i(\tau)\)，使
\[
v_i=\operatorname{clip}_{[-a,8]}(\tau t_i-\mu_i),
\qquad
\mathbb E_pv_i=0.
\tag{41}
\]
这里 \(\operatorname{clip}_{[l,h]}(x)=\max\{l,\min\{x,h\}\}\)。可以连续选择这些中心：取使截断均值不大于零的最小中心。均值关于中心连续且单调不增，由正值变到负值，所以该最小中心存在且均值恰为零。若输入函数在一致范数下改变至多 \(\delta\)，将原中心分别平移 \(\pm\delta\) 即给出新最小中心的上下界，故所选中心也至多改变 \(\delta\)。

令
\[
m=\tau c+\sum_i\mu_i,\qquad
S=m+\sum_i v_i,
\]
\[
\sigma^2=\sum_i\mathbb E_pv_i^2,\qquad
y^2=\mathbb E_pS^2=m^2+\sigma^2.
\tag{42}
\]
最后一个等式只用了两两独立和中心化。

在 \(\tau=0\) 时，所有量 \(m,v_i,y\) 都为零。

以下期望若未加下标，均相对于 \(p\)。

---

## 5.3 将低尾和高尾分开

设 \(\tau>0\)，记
\[
u_i=\tau t_i-\mu_i,
\qquad
b_i=1-\exp\left(\frac{\min(u_i+a,0)}{\tau}\right),
\]
\[
\alpha=\prod_i(1-b_i),\qquad B=1-\alpha,
\qquad P=\sum_i\mathbb E b_i,\qquad\beta=\mathbb E B.
\]
有 \(0\le b_i<1\)。由于
\[
\tau R=m+\sum_i u_i,\qquad
u_i-v_i=\min(u_i+a,0)+(u_i-8)_+,
\]
定义高尾余项
\[
z=\alpha e^{S/\tau}
\left(\exp\left(\frac1\tau\sum_i(u_i-8)_+\right)-1\right).
\]
于是
\[
e^R=\alpha e^{S/\tau}+z,\qquad z\ge0,
\tag{43}
\]
其中 \(z\) 只能在至少一个 \(u_i>8\) 时非零。

乘积展开的初等并集界给出
\[
0\le\sum_i b_i-B\le\sum_{i<j}b_ib_j.
\]
取期望，由两两独立，
\[
0\le P-\beta
\le\sum_{i<j}(\mathbb E b_i)(\mathbb E b_j)
\le\frac{k-1}{2k}P^2.
\tag{44}
\]

在 \(\tau=0\) 附近没有截断，故可将 \(P\) 连续延拓为 \(P(0)=0\)。

暂时假设
\[
y\le\frac{3a}{5},\qquad
P\le\frac{3a}{40}.
\tag{45}
\]

由 \(a\le6/5\) 和 \(ka=6\)，
\[
S\ge-6-\frac{3a}{5}\ge-\frac{168}{25}.
\tag{46}
\]
发生上截断时，
\[
S\ge8-(k-1)a-\frac{3a}{5}\ge2.
\tag{47}
\]

定义
\[
J=-\mathbb E BS.
\]

由于 \(b_i>0\) 时 \(v_i=-a\)，而其余各坐标分别独立于 \(b_i\)，有
\[
-\mathbb E\left(\sum_i b_i\right)S=(a-m)P.
\]
又由 \(S\ge m-ka\)，得到
\[
\begin{aligned}
J
&=(a-m)P+\mathbb E\left(\sum_i b_i-B\right)S\\
&\ge aP-m\beta-ka(P-\beta).
\end{aligned}
\tag{48}
\]

另一方面，不能忽略 \(q\) 的归一化。由 (43) 和 \(e^v\ge1+v\)，
\[
1\ge\mathbb E\alpha e^{S/\tau}
\ge1-\beta+\frac{m+J}{\tau}.
\]
所以
\[
m\le\tau\beta-J\le\beta-J.
\tag{49}
\]
代回 (48)，得到关键的低尾估计
\[
J(1-\beta)
\ge aP-\beta^2-ka(P-\beta).
\tag{50}
\]
由 (44) 及 \(ka=6\)，右侧至少为
\[
aP-4P^2.
\]
在 (45) 的范围内，\(0\le\beta\le P\le9/100\)，且 \(aP-4P^2\ge7aP/10\)。因为 \(0<1-\beta\le1\)，故有
\[
\boxed{J\ge\frac7{10}aP.}
\tag{51}
\]

注意这里没有假设 \(q\) 两两独立。

还需要二阶估计。条件于第 \(i\) 个坐标，在 \(b_i>0\) 时，
\[
S=m-a+\sum_{j\ne i}v_j.
\]
条件均值中的最后一项为零，并且
\[
\mathbb E\left[\left(\sum_{j\ne i}v_j\right)^2\middle|z_i\right]
\le(k-1)\sum_{j\ne i}\mathbb Ev_j^2
\le(k-1)\sigma^2.
\]
这里使用逐点 Cauchy 不等式，再利用各 \(v_j^2\) 分别独立于 \(z_i\)，没有使用条件两两独立。

因此
\[
\begin{aligned}
\mathbb E BS^2
&\le\sum_i\mathbb E b_iS^2\\
&\le\big((a-m)^2+(k-1)\sigma^2\big)P\\
&\le\left(\frac{11}{5}a+\frac{54}{25}\right)aP
\le\frac{24}{5}aP.
\end{aligned}
\tag{52}
\]
倒数第二步具体使用了 \(|m|,\sigma\le y\le3a/5\) 及 \(ka=6\)：
\[
(a-m)^2+(k-1)\sigma^2
\le\left(\frac{64}{25}+\frac{9(k-1)}{25}\right)a^2
=\left(\frac{11}{5}a+\frac{54}{25}\right)a.
\]
最后一步使用 \(a\le6/5\)。

---

## 5.4 一个同时控制两种距离的有界检验函数

定义
\[
f(s)=\frac{7s}{7+s},
\qquad
g(s)=e^sf(s)-s.
\]

对于
\[
s\ge-\frac{168}{25},
\]
有
\[
g(s)\ge\frac{s^2}{7},
\qquad
g(s)\ge\frac65(e^{s/2}-1)^2,
\tag{53}
\]
第一式在 \(s\ne0\) 时严格。

证明如下。

当 \(s=-x\le0\) 时，\(0\le x\le168/25\)。由指数函数凸性和
\[
e^{-84/25}<\frac1{25}
\]
可得
\[
e^{-x/2}\le1-\frac{x}{7},
\]
除 \(x=0\) 外严格。于是
\[
g(-x)
=x\left(1-\frac{e^{-x}}{1-x/7}\right)
\ge x(1-e^{-x/2}).
\]
右侧至少为 \(x^2/7\)，也至少为 \(2(1-e^{-x/2})^2\)。

当 \(s\ge0\) 时，
\[
g(s)=s\left(\frac{e^s}{1+s/7}-1\right)
\ge s(e^{6s/7}-1).
\]
这立即给出第一式。若 \(0\le s\le2\)，由凸性
\[
e^{s/2}-1\le s,\qquad
e^{6s/7}-1\ge\frac{12}{7}(e^{s/2}-1),
\]
得到第二式。若 \(s\ge2\)，则
\[
e^{-s}g(s)=f(s)-se^{-s}
\ge\frac{14}{9}-2e^{-2}>\frac65,
\]
再次得到第二式。

定义
\[
K=\mathbb E_qf(S)-\mathbb E_pS,\qquad
G=\mathbb E\alpha g(S).
\]

因为 \(f(s)\) 与 \(s\) 同号且 \(0<\tau\le1\)，
\[
e^{S/\tau}f(S)\ge e^Sf(S).
\]
结合 (43)、(47)，得到
\[
\boxed{K\ge G+J+\frac65\mathbb E z.}
\tag{54}
\]

由 (51)—(53)，
\[
\begin{aligned}
K
&\ge\frac17(y^2-\mathbb E BS^2)
+\frac7{10}aP+\frac65\mathbb E z\\
&\ge\frac{y^2}{7}+\frac{aP}{70}+\frac65\mathbb E z.
\end{aligned}
\tag{55}
\]
当 \(y>0\) 时，严格有 \(K>y^2/7\)，因为这时 \(S\ne0\) 的集合具有正 \(p\) 概率，而 \(\alpha>0\)。

下面分别从边缘偏差和参考分布距离给出上界。

### 第一种上界

由于
\[
f(s)=s-\frac{s^2}{7+s}\le s,
\]
有
\[
K\le\sum_i(\mathbb E_q-\mathbb E_p)v_i.
\]
使用恒等式
\[
q_i-p_i
=2\sqrt{p_i}(\sqrt{q_i}-\sqrt{p_i})
+(\sqrt{q_i}-\sqrt{p_i})^2
\]
及 \(v_i\le8\)，得到
\[
K\le2\sigma D_h+8D_h^2
\le2yD_h+8D_h^2.
\tag{56}
\]
结合 (55)，
\[
y\le(7+\sqrt{105})D_h,
\]
进而
\[
K\le(22+2\sqrt{105})D_h^2
\le7\left(\frac52D_h\right)^2.
\tag{57}
\]
最后一个不等式在 \(D_h>0\) 时严格；当 \(D_h=0\) 时，由 (55)、(56) 得 \(y=K=0\)。

### 第二种上界

因为 \(r_i=p_i\)，所以
\[
\mathbb E_rS=\mathbb E_pS.
\]
对每个词逐点配方：
\[
Sr+7(\sqrt r-\sqrt q)^2-f(S)q
=(7+S)\left(\sqrt r-\frac7{7+S}\sqrt q\right)^2.
\tag{58}
\]
由 (46)，右侧非负。求和得到
\[
K\le7d^2.
\tag{59}
\]
这一步允许 \(r\) 在 \(p\) 的支撑之外有正质量。

合并 (57)、(59)，得到
\[
\boxed{K\le7\epsilon^2.}
\tag{60}
\]

---

## 5.5 连续性封闭与最终估计

若
\[
\epsilon<\frac{18}{35k}=\frac{3a}{35},
\tag{61}
\]
则
\[
K<\frac9{175}a^2
\]
在 (45) 成立的整个区间内有效。

从 \(\tau=0\) 连续出发，若第一次达到 \(y=3a/5\)，由 (55) 得
\[
K\ge\frac9{175}a^2,
\]
矛盾。

若第一次达到 \(P=3a/40\)，由 (51)、(54) 得
\[
K\ge\frac{21}{400}a^2>\frac9{175}a^2,
\]
同样矛盾。

因此 (45) 一直成立到 \(\tau=1\)。

此时在 \(p\) 的支撑上有
\[
q/p=\alpha e^S+z.
\]
逐点有
\[
(\sqrt{\alpha e^S+z}-1)^2
\le B+z+\alpha(e^{S/2}-1)^2.
\tag{62}
\]
这是因为
\[
\sqrt{\alpha e^S+z}\ge\alpha e^{S/2}.
\]
由 (53)、(54)，
\[
H_0^2\le\beta+\frac56(K-J).
\tag{63}
\]
再由 \(\beta\le P\)、\(J\ge7aP/10\)、\(7a/10\le6/5\)，
\[
H_0^2\le\frac{10}{7a}K
\le\frac{10}{a}\epsilon^2
=\frac{5k}{3}\epsilon^2.
\]
这证明 (37)。

若不满足 (61)，则使用 \(H_0\le\sqrt2\)，得
\[
H_0\le\frac{35\sqrt2}{18}k\epsilon.
\]
结合小误差情形即得 (36)。

---

## 5.6 五方情形的加强

现在令 \(k=5\)，故 \(a=6/5\)。若
\[
\epsilon\le1/\sqrt{99},
\]
则 (61) 成立，且
\[
P\le\frac9{100}.
\]

由 (44)，
\[
P-\beta\le\frac25P^2,
\qquad
\beta\ge\frac{24}{25}P.
\tag{64}
\]

保留 (50) 中更精确的项，不将其全部粗估。得到
\[
\begin{aligned}
\frac{J}{a}(1-\beta)
&\ge P-5(P-\beta)-\frac56\beta^2\\
&=\beta(1-\beta)+\frac16\beta^2-4(P-\beta)\\
&\ge \beta(1-\beta)-\frac85\beta^2.
\end{aligned}
\tag{65}
\]
最后一步使用 (64) 与
\[
\frac85\left(\frac{25}{24}\right)^2-\frac16
=\frac{113}{72}<\frac85.
\]

定义
\[
\ell(v)=v-\frac85\frac{v^2}{1-v}.
\]
该函数在 \([0,1/10]\) 上严格递增，因为
\[
\ell'(v)=1-\frac85\frac{v(2-v)}{(1-v)^2}>0.
\]

现在
\[
\ell(\beta)\le\frac Ja\le\frac Ka
\le\frac{35}{594}
<\frac{31}{525}
=\ell(1/15).
\]
因此 \(\beta<1/15\)。

由 (63)、(65)，
\[
H_0^2
\le\frac Ka+\frac85\frac{\beta^2}{1-\beta}
<\frac1{15}.
\]
这证明 (38)。

最后，对零权重用 \(w_i+\delta\) 作正逼近并令 \(\delta\downarrow0\)。有限集合上归一化分母收敛到正数，各 Hellinger 距离连续，故 (36) 及具有开条件的 (37) 传到极限。对于 (38) 的闭条件，注意
\[
\frac1{\sqrt{99}}
<\sqrt{\frac6{35}\ell(1/15)}
=\sqrt{\frac{62}{6125}}
<\frac{18}{175}.
\]
正权证明只需 \(\epsilon\) 小于这个中间阈值，就同时有 (61) 和 \(K/a\le(35/6)\epsilon^2<\ell(1/15)\)，从而仍有 \(H_0^2<1/15\)。因此当极限满足 \(\epsilon\le1/\sqrt{99}\) 时，充分接近的正权逼近也满足该加强证明的条件，取极限即得 (38) 的非严格上界。

定理 5 证毕。

---

## 5.7 可测空间版本

定理 5 也适用于有限个任意可测空间 \((\mathcal X_i,\mathcal A_i)\) 的乘积，使用乘积 \(\sigma\)-代数。对概率测度 \(p,q\)，定义
\[
h(p,q)^2=\int
\left(\sqrt{\frac{dp}{d\nu}}-\sqrt{\frac{dq}{d\nu}}\right)^2d\nu,
\]
其中 \(\nu\) 可取 \(p+q\)，也可取任意同时支配二者的有限测度，结果由换密度公式不变。设 \(p\) 的坐标两两独立，\(r_i=p_i\)，以 (35) 右侧的归一化乘积权重作为 \(dq/dp\)，即 \(dq/dp=\prod_iw_i/\mathbb E_p\prod_iw_i\)。要求各权重为非负有限值可测函数，并且
\[
0<\int\prod_iw_i\,dp<\infty.
\]

先对具有严格正下界和有限上界的权重证明。此时各 \(t_i\) 有界，第 5.2 节最小中心的连续性论证不变，\(\tau=0\) 附近仍没有截断。有限求和换成积分；(52) 中的条件期望相对于坐标生成的 \(\sigma\)-代数，不需要假设存在逐点正则条件分布。

在 (56) 中使用 \(p_i+q_i\) 下的边缘密度，在 (58) 中使用 \(q+r\) 下的联合密度。(46) 是整个乘积空间上的逐点界，故 (58) 在 \(r\) 不绝对连续于 \(p\) 时仍可积分。

一般权重应按如下顺序逼近：
\[
w_i^{(L,\delta)}=\min(w_i,L)+\delta.
\]
先固定 \(L\)，令 \(\delta\downarrow0\)，再令 \(L\uparrow\infty\)。有界收敛和单调收敛给出归一化密度的 \(L^1\) 收敛；利用
\[
(\sqrt x-\sqrt y)^2\le|x-y|
\]
得到联合分布的 Hellinger 收敛。取边缘不增加全变差，故各边缘也按 Hellinger 距离收敛。由三角不等式，\(H_0,D_h,d,\epsilon\) 均收敛，(37)、(38) 的条件按第 5.6 节的极限论证处理。

不能在没有额外可积性条件时直接给所有未截断权重加正数，因为部分权重的乘积可能不可积。

---

# 6. 量子局部滤波刚性

## 6.1 维数无关的线性估计

设 \(k\ge2\)，\(k_*=\max\{k,5\}\)，\(\psi\) 是 \(k\) 方 2-uniform 单位纯态，局部维数为 \(d_i\)。令
\[
\varphi=\frac{(\bigotimes_i A_i)\psi}
{\|(\bigotimes_i A_i)\psi\|_2}
\]
为非零输出的归一化，其中 \(A_i\) 是方形复矩阵。

定义量子单方 Hellinger 偏差
\[
h_i^{\mathrm q}
=\left\|\sqrt{\rho_i^\varphi}-\frac{I_{d_i}}{\sqrt{d_i}}\right\|_F,
\]
以及
\[
D_{\mathrm q}^2=\sum_i(h_i^{\mathrm q})^2,
\qquad
h_{\max}^{\mathrm q}=\max_i h_i^{\mathrm q}.
\tag{66}
\]

**定理 6（量子局部滤波刚性）。**

对任意与 \(\varphi\) 同格式的 1-uniform 单位纯态 \(\eta\)，令
\[
\epsilon_{\mathrm q}
=\min\left\{\partial(\varphi,\eta),\frac52D_{\mathrm q}\right\}.
\]
则
\[
\boxed{
d_{\mathrm{LU}}(\varphi,\psi)
\le\frac{35\sqrt2}{18}k_*\epsilon_{\mathrm q}.
}
\tag{67}
\]
当 \(\epsilon_{\mathrm q}<18/(35k_*)\) 时，
\[
\boxed{
d_{\mathrm{LU}}(\varphi,\psi)
\le\sqrt{\frac{5k_*}{3}}\,\epsilon_{\mathrm q}.
}
\tag{68}
\]
对于 \(2\le k\le5\)，
\[
\epsilon_{\mathrm q}\le1/\sqrt{99}
\quad\Longrightarrow\quad
d_{\mathrm{LU}}(\varphi,\psi)\le1/\sqrt{15}.
\tag{69}
\]

特别地，不须预先指定参考态，即有
\[
\boxed{
d_{\mathrm{LU}}(\varphi,\psi)
\le\frac{175\sqrt2}{36}k_*\sqrt{k}\ h_{\max}^{\mathrm q}.
}
\tag{70}
\]

**证明。**

对各 \(A_i\) 作极分解
\[
A_i=U_iP_i,\qquad P_i\ge0.
\]
即使 \(A_i\) 奇异，由于输入输出同维，也可以将极分解中的部分等距映射补成酉矩阵 \(U_i\)。

在各 \(P_i\) 的正交本征基中写
\[
P_i|z_i\rangle=\lambda_i(z_i)|z_i\rangle.
\]

测量源态得到
\[
p(z)=|\langle z|\psi\rangle|^2.
\]
2-uniform 性质保证
\[
p_i(z_i)=1/d_i,\qquad
p_{ij}(z_i,z_j)=1/(d_id_j).
\]
因此 \(p\) 的坐标两两独立。

在相应的输出基 \(U_i|z_i\rangle\) 中测量 \(\varphi\)，得到
\[
q(z)=\frac{p(z)\prod_i\lambda_i(z_i)^2}
{\mathbb E_p\prod_i\lambda_i(z_i)^2}.
\]
这是 (35) 的乘积倾斜。

由于所有 \(P_i\) 的本征值非负，\(\varphi\) 与 \((\bigotimes_iU_i)\psi\) 在输出基中的对应系数同时非零时相位一致，出现零系数时其差的模也等于两模之差的绝对值。因此
\[
\left\|\varphi-(\bigotimes_iU_i)\psi\right\|_2
=h(p,q).
\tag{71}
\]

再者，
\[
h(p_i,q_i)^2
=2-\frac2{\sqrt{d_i}}\sum_j\sqrt{(\rho_i^\varphi)_{jj}}.
\]
将 \(\rho_i^\varphi\) 写成谱分解，对每个对角元使用平方根的凹性，得到
\[
\sum_j\sqrt{(\rho_i^\varphi)_{jj}}
\ge\operatorname{tr}\sqrt{\rho_i^\varphi}.
\]
所以
\[
h(p_i,q_i)\le h_i^{\mathrm q}.
\tag{72}
\]

在同一输出乘积基中测量 \(\eta\)，得到联合分布 \(r\)。因为 \(\eta\) 是 1-uniform，
\[
r_i=p_i.
\]
由复数的反三角不等式，选取使向量距离最小的整体相位，有
\[
h(q,r)\le\partial(\varphi,\eta).
\tag{73}
\]

由 (71)—(73)，有 \(d_{\mathrm{LU}}(\varphi,\psi)\le H_0\) 和 \(\epsilon\le\epsilon_{\mathrm q}\)。应用定理 5 得 (67)—(69)。实际上这些上界对 (71) 左侧本身成立，且其中的 \(D_{\mathrm q}\) 可换成上述输出测量基下的经典 \(D_h\)。最后，取 \(\eta=\psi\)，使用 \(\epsilon_{\mathrm q}\le(5/2)D_{\mathrm q}\) 和 \(D_{\mathrm q}\le\sqrt{k}\,h_{\max}^{\mathrm q}\)，即得 (70)。证毕。

---

## 6.2 精确情形

如果滤波输出本身是 1-uniform，则 \(D_{\mathrm q}=0\)，从而
\[
d_{\mathrm{LU}}(\varphi,\psi)=0.
\]
由于局部酉群紧致，
\[
\varphi\simeq_{\mathrm{LU}}\psi.
\]

还可以得到更强的结论：每个 \(A_i\) 必为非零标量乘以酉矩阵。

事实上，每个输出单方约化的支撑包含于 \(\operatorname{im}A_i\)，满秩因而保证方阵 \(A_i\) 可逆。又由 (72) 得 \(D_h=0\)，再由 (39) 得 \(p=q\)，于是
\[
c+\sum_i\ln\lambda_i(z_i)^2=0
\qquad p\text{-几乎处处}.
\]
对两侧取方差，由两两独立，
\[
\sum_i\operatorname{Var}_{p_i}\bigl(\ln\lambda_i^2\bigr)=0.
\]
因为 \(p_i\) 在全部本征基字母上均匀，每个 \(\lambda_i\) 必为常数。

这解释了为何精确平衡的结论成立，也说明仅有精确正规形定理并不能替代前面的定量估计。

---

## 6.3 范数选择不能省略

若将 (70) 的右侧改成通常的单方迹范数偏差，并仍要求线性控制向量距离，则结论为假。

取局部维数为 \(D\) 的任意五方 2-uniform 态，例如 \(\Gamma_N^{\otimes m}\)。仅在第一方施行秩 \(D-1\) 的正交投影，其他方不变，归一化得到 \(\varphi\)。

由于两方约化最大混合，其他四方的单方约化仍最大混合。第一方约化为秩 \(D-1\) 的归一化投影，因此
\[
\max_i\|\rho_i^\varphi-I/D\|_1=\frac2D.
\]
另一方面，第一方切割上的施密特秩至多为 \(D-1\)。任一源局部酉像在该切割上的施密特系数全为 \(1/\sqrt D\)，故
\[
d_{\mathrm{LU}}(\varphi,\psi)
=\sqrt{2-2\sqrt{1-1/D}}
\ge D^{-1/2}.
\]
上式中的等号由不改变源局部基即能达到相应重叠得到。

两者比值趋于无穷。

因此：

- Hellinger 偏差允许维数无关的线性估计；
- 迹范数偏差一般只能给出平方根量级控制：由于 \(I/d_i\) 与 \(\rho_i^\varphi\) 可同时对角化，由 \((\sqrt x-\sqrt y)^2\le|x-y|\) 得 \((h_i^{\mathrm q})^2\le\|\rho_i^\varphi-I/d_i\|_1\)，代入 (70) 给出上界，而上述例子排除了更高的统一 Hölder 指数；
- 若采用未加维数因子的 Hilbert–Schmidt 密度矩阵偏差，甚至不能保证维数无关的趋零模。沿偶数 \(D\to\infty\) 取秩 \(D/2\) 的投影即可：最大单方 Hilbert–Schmidt 偏差为 \(D^{-1/2}\)，但由相同的施密特秩论证，到源局部酉轨道的距离为 \(\sqrt{2-\sqrt2}\)。

---

# 7. 从高局部酉保真度到精确稳定子标号同构

这是无催化近似障碍的第二个核心步骤。

## 7.1 一个更一般的稳定子精确化定理

称参与方指标集的非空子集 \(J\) 为稳定子标号群 \(M\) 的**极小支撑**，如果
\[
M[J]\ne\{0\},
\qquad M[K]=\{0\}\quad(K\subsetneq J).
\]

考虑如下条件：

\[
\begin{gathered}
\text{存在一族极小支撑 }\mathcal J,\quad |J|\ge3\ (J\in\mathcal J),\\
M=\sum_{J\in\mathcal J}M[J].
\end{gathered}
\tag{74}
\]

五环态满足 (74)：由引理 2，连续三元组是极小支撑，而其中的生成元生成全部图态标号群。

**定理 7（稳定子精确化）。**

设 \(\psi\) 是标号群 \(M\) 满足 (74) 的有限阿贝尔 Pauli 稳定子纯态，\(\eta\) 是标号群为 \(M'\) 的另一有限阿贝尔 Pauli 稳定子纯态。两者逐方维数相同，即各方字母群满足 \(|B_i|=|B_i'|=d_i\)，但不预设 \(B_i\) 和 \(B_i'\) 同构。目标侧的 Weyl 算符和交换因子分别记作 \(W_i'\) 和 \(\Omega_i'\)。

若存在逐方酉 \(U_i\) 使
\[
F\bigl((\bigotimes_iU_i)\psi,\eta\bigr)>\frac78,
\tag{75}
\]
则存在逐方群同构
\[
\Theta_i:P(B_i)\longrightarrow P(B_i')
\]
满足
\[
\Omega_i'(\Theta_i u,\Theta_i v)=\Omega_i(u,v),
\tag{76}
\]
且
\[
(\bigoplus_i\Theta_i)M=M'.
\tag{77}
\]
特别地，\(\psi\) 与 \(\eta\) 精确局部酉等价。实现精确等价的局部酉不必是 (75) 中给定的那一组。

因此，对于不局部酉等价的这类稳定子态，
\[
\boxed{
\max_{U_i}F\bigl((\bigotimes_iU_i)\psi,\eta\bigr)\le\frac78.
}
\tag{78}
\]

这个阈值强于 \(63/64\)。证明不要求任何局部字母群是向量空间。

---

## 7.2 极小支撑上的正交简单张量展开

写
\[
\xi=(\bigotimes_iU_i)\psi,\qquad F=F(\xi,\eta).
\]

固定 \(J\in\mathcal J\)。对于任意真子集 \(K\subsetneq J\)，源约化为 \(I/d_K\)。

目标约化由 (4) 是秩 \(d_K/|M'[K]|\) 的平坦态。投影到目标在该切割一侧的支撑，得到
\[
F\le\frac1{|M'[K]|}.
\tag{79}
\]
理由是，\(\eta\) 属于该投影的像，而 \(\xi\) 在其上的平方范数恰为投影秩除以 \(d_K\)。

由 \(F>7/8\)，可知所有这样的 \(M'[K]\) 都平凡。

因此 \(M'[J]\) 投影到 \(J\) 内任一单方标号群都是单射：若两个标号在该方相同，其差将支撑于真子集。

令
\[
G_J=M[J].
\]
对 \(u\in G_J\)，去掉整体相位之后，源稳定子在 \(j\in J\) 的局部槽为
\[
A_j(u)=U_jW_j(\pi_j u)U_j^*.
\]
目标标号 \(v\in M'[J]\) 的局部槽为 \(W'_j(\pi_jv)\)。

定义
\[
c_j(u,v)=
\frac1{d_j}
\left|\operatorname{tr}\bigl(W'_j(\pi_jv)^*A_j(u)\bigr)\right|.
\tag{80}
\]
由目标 Pauli 算符的正交性和投影单射，
\[
\sum_{v\in M'[J]}c_j(u,v)^2\le1.
\tag{81}
\]

记
\[
L_J(u)=\sum_{v\in M'[J]}\prod_{j\in J}c_j(u,v).
\tag{82}
\]

写 \(U=\bigotimes_iU_i\)，\(S_\xi(u)=US(u)U^*\)。由于 \(S'_J(v)^*=S'_J(-v)\)，(4) 中的目标约化也可写成
\[
\rho_J^\eta=\frac1{d_J}\sum_{v\in M'[J]}S'_J(v)^*.
\]
将它与 \(S_\xi(u)\) 在 \(J\) 上的算符因子取迹配对，逐项分解为各槽的迹并取绝对值，得到
\[
|\langle\eta,S_\xi(u)\eta\rangle|
\le L_J(u),
\tag{83}
\]
其中 \(S_\xi(u)\) 是固定 \(\xi\) 的带相位稳定子。

一方面，写
\[
\eta=\sqrt F\,\xi+\sqrt{1-F}\,\xi^\perp
\]
并适当调相。因 \(S_\xi(u)\) 是固定 \(\xi\) 的酉算符，
\[
|\langle\eta,S_\xi(u)\eta\rangle|\ge2F-1.
\]
另一方面，对 \(u\in G_J\) 平均稳定子得到一个固定 \(\xi\) 的正交投影，所以
\[
F\le\frac1{|G_J|}\sum_{u\in G_J}L_J(u).
\]

综上，
\[
\boxed{
L_J(u)\ge2F-1>\frac34\quad(\forall u),
\qquad
\mathbb E_uL_J(u)\ge F.
}
\tag{84}
\]

---

## 7.3 同一个目标标号支配所有槽

由 \(|J|\ge3\) 和 (81)，对任意固定槽 \(j\)，
\[
L_J(u)\le\max_v c_j(u,v).
\tag{85}
\]
证明是提出该槽的最大值，再对另外两个槽用 Cauchy，其余因子至多为一。

因此，每个槽有唯一一个系数超过 \(3/4\)。该系数也是在完整目标 Pauli 基中的唯一最大系数，因为其平方已经超过 \(1/2\)。

还须证明各槽选择的是同一个 \(v\)。

假设两个槽的最大系数在不同位置。令其平方系数列为 \(p_v,q_v\)，相应最大值为 \(P_0,Q_0>1/2\)。由最大值位置不同，
\[
\sum_vp_vq_v
\le P_0(1-Q_0)+(1-P_0)Q_0
<\frac12.
\]
再对第三个槽使用 Cauchy，得到
\[
L_J(u)<\frac1{\sqrt2},
\]
与 (84) 矛盾。

故存在唯一共同标号
\[
\lambda_J(u)\in M'[J].
\tag{86}
\]

---

## 7.4 精确化为群同态

对酉矩阵采用射影 Hilbert–Schmidt 角距离
\[
\angle(A,B)=
\arccos\frac{|\operatorname{tr}(A^*B)|}{d}.
\]
这是单位球面角距离对标量相位取商得到的距离，满足三角不等式，并在左、右乘酉矩阵时不变。不同无相位 Pauli 标号之间的角距离为 \(\pi/2\)。

令
\[
\theta_j(u)=\arccos c_j(u,\lambda_J(u)),
\qquad
\theta(u)=\frac1{|J|}\sum_{j\in J}\theta_j(u).
\]
由 (84)、(85)，所有 \(\theta_j(u)<\pi/4\)。

将 (82) 分成共同最大项与其余项。由 (81) 和 Cauchy，
\[
L_J(u)
\le \prod_{j\in J}\cos\theta_j(u)
+\prod_{j\in J}\sin\theta_j(u).
\]
这里对其余项的两个槽使用 Cauchy，对其他各槽使用最大模不超过该槽的 \(\ell_2\) 范数；由 (81)，去掉最大项后第 \(j\) 槽的 \(\ell_2\) 范数至多为 \(\sin\theta_j(u)\)。利用 \(\log\cos\) 和 \(\log\sin\) 在相应开区间上的凹性（零角情形取连续极限），并用 \(|J|\ge3\)，得到
\[
L_J(u)\le g_0(\theta(u)),
\qquad
g_0(x)=\cos^3x+\sin^3x.
\tag{87}
\]

在 \([0,\pi/4]\) 上 \(g_0\) 单调递减，并且
\[
g_0(3\pi/16)<\frac34,\qquad
g_0(\pi/8)<\frac78.
\tag{88}
\]
例如，令 \(v=\sin x\cos x\)，则
\[
g_0(x)^2=1-3v^2+2v^3.
\]
在 \(x=3\pi/16\) 时 \(v>23/50\)，在 \(x=\pi/8\) 时 \(v>1/3\)，分别代入这个递减表达式即可验证 (88)。

由 (84)、(87)，
\[
\theta(u)<3\pi/16.
\tag{89}
\]

现在称有序对 \((x,y)\) 为坏对，如果
\[
\lambda_J(x)-\lambda_J(y)\ne\lambda_J(x-y).
\]
由于目标标号在每个槽上的投影均单射，坏对在每个槽上都给出不同的 Pauli 标号。源算符则满足
\[
A_j(x)A_j(y)^*\sim A_j(x-y),
\]
其中 \(\sim\) 表示相差标量相位。因此角距离三角不等式给出
\[
\theta_j(x)+\theta_j(y)+\theta_j(x-y)\ge\frac\pi2.
\]
在槽上平均，再用 (89)，得到
\[
\theta(x)+\theta(y)>\frac{5\pi}{16}.
\tag{90}
\]
特别地，两者都大于 \(\pi/8\)。

在 \([\pi/8,3\pi/16]\) 上，
\[
g_0''(x)
=3(\cos x+\sin x)(3\sin x\cos x-1)\ge0.
\]
记 \(a_0=\pi/8,\ b_0=3\pi/16\)。由 (89)、(90)，两角均在 \([a_0,b_0]\) 中，且其和大于 \(a_0+b_0\)。凸性使 \(g_0\) 不超过连接两端点的割线；该割线递减，所以它在这两角上的值之和不超过两端点值之和。因此
\[
L_J(x)+L_J(y)
\le g_0(\theta(x))+g_0(\theta(y))
\le g_0(\pi/8)+g_0(3\pi/16)
<\frac{13}{8}.
\tag{91}
\]

假设 \(\lambda_J\) 不是群同态，取 \(u,v\) 满足
\[
\lambda_J(u+v)\ne\lambda_J(u)+\lambda_J(v).
\]
对任意 \(t\in G_J\)，三个元素
\[
t,\quad t+u,\quad t+u+v
\]
给出的有序对 \((t+u,t)\)、\((t+u+v,t+u)\)、\((t+u+v,t)\) 中，至少有一个坏对；否则前两个差分恒等式相加再与第三个比较，就得到上述被否定的等式。

由 (91) 和 \(L_J\le1\)，
\[
L_J(t)+L_J(t+u)+L_J(t+u+v)<\frac{21}{8}.
\]
对均匀 \(t\) 取平均，得到
\[
\mathbb E_t L_J(t)<\frac78,
\]
与 (84) 矛盾。

故
\[
\boxed{\lambda_J:G_J\to M'[J]\text{ 是群同态。}}
\tag{92}
\]

这个步骤利用了同一三方或多方支撑上的联合标号一致性，而不是只对每个槽分别作近似舍入。

---

## 7.5 从近似算符到精确交换因子

固定一个参与方 \(i\)，以及两个包含 \(i\) 的生成极小支撑 \(J,K\in\mathcal J\)。它们允许相同。以下涉及 \(\lambda_J\) 的支撑均取自 (74) 中选定的族。

固定 \(x\in M[J]\)，记该方的源算符为 \(A=A_i(x)\)，对应目标标号为 \(\alpha=\pi_i\lambda_J(x)\)。

对 \(y\in M[K]\)，记该方的源算符为 \(C_y\)，对应目标算符为
\[
B_y=W'_i(\beta_y),
\qquad
\beta_y=\pi_i\lambda_K(y).
\]
定义
\[
\gamma_y=\Omega_i(\pi_i y,\pi_i x).
\]
于是
\[
A^*C_yA=\gamma_yC_y.
\]

记
\[
T_y=\frac1{d_i}\operatorname{tr}(A^*B_yAB_y^*).
\]

将 \(B_y\) 正交分解成沿 \(C_y\) 的分量及其余分量。酉共轭算符 \(V\mapsto A^*VA\) 保持该正交分解，得到
\[
\operatorname{Re}(\overline{\gamma_y}T_y)
\ge2|\langle C_y,B_y\rangle_{d_i}|^2-1.
\tag{93}
\]
由共同最大标号的选取及 (85)，\(|\langle C_y,B_y\rangle_{d_i}|\ge L_K(y)\)。对 \(M[K]\) 中均匀的 \(y\) 取平均，由 (84) 和 Jensen 不等式，
\[
\mathbb E_y\operatorname{Re}(\overline{\gamma_y}T_y)
\ge2F^2-1>\frac12.
\tag{94}
\]

另一方面，将 \(A\) 在完整目标 Pauli 基中展开：
\[
A=\sum_{\delta}a_\delta W'_i(\delta),
\qquad \sum_\delta|a_\delta|^2=1.
\]
则
\[
T_y=\sum_\delta|a_\delta|^2\Omega_i'(\beta_y,\delta).
\tag{95}
\]

由于 (92)，
\[
y\longmapsto \overline{\gamma_y}\Omega_i'(\beta_y,\delta)
\]
是 \(M[K]\) 上的特征。其平均值等于一或零，取决于是否为平凡特征。

如果 \(\alpha\) 对应的交换因子有任何一个错误，那么 (95) 在乘以 \(\overline{\gamma_y}\) 并平均后，\(\alpha\) 项将完全消失。但
\[
|a_\alpha|>\frac34,
\]
故剩余总质量小于 \(7/16\)，与 (94) 矛盾。

因此对每个 \(y\in M[K]\) 都有 \(\Omega_i'(\beta_y,\alpha)=\gamma_y\)。将双方取倒数，利用交替双特征交换两个变量时取逆，得到
\[
\boxed{
\Omega_i'(\pi_i\lambda_J(x),\pi_i\lambda_K(y))
=\Omega_i(\pi_i x,\pi_i y).
}
\tag{96}
\]

这避免了以固定数值精度直接区分可能非常接近的高阶单位根。关键是整个非平凡特征的平均值为零。

---

## 7.6 拼接局部标号同构

首先说明 \(\pi_iM=P(B_i)\)。

若 \(B_i\) 非平凡，则 \(i\) 必属于某个生成极小支撑。否则 \(\pi_iM=0\)，所有仅作用于 \(i\) 的标号都与 \(M\) 交换，由 \(M=M^\perp\) 它们又应属于 \(M\)，矛盾。

极小支撑条件又说明不存在仅支撑在 \(i\) 上的非零标号。记 \(\iota_i\) 为将局部标号在其他方补零的嵌入，则
\[
(\pi_iM)^\perp
=\{u:\iota_i u\in M^\perp\}
=\{u:\iota_i u\in M\}
=\{0\}.
\]
由非退化性和正交补阶数公式得到 \(\pi_iM=P(B_i)\)。当 \(B_i\) 平凡时此结论也成立。

在 \(P(B_i)\oplus P(B_i')\) 中，令 \(\mathcal R_i\) 是由全部
\[
(\pi_i x,\pi_i\lambda_J(x)),
\qquad J\ni i,\ x\in M[J]
\]
生成的子群。

其第一投影满射。由 (96) 和双特征性，任意
\[
(u,u'),(v,v')\in\mathcal R_i
\]
都满足
\[
\Omega_i(u,v)=\Omega_i'(u',v').
\tag{97}
\]

若 \((u,0)\in\mathcal R_i\)，则 \(u\) 与第一投影中的所有元素交换，故 \(u=0\)。因此第二投影是单射。

两边标号群阶数相同，都是 \(d_i^2\)，于是
\[
d_i^2\le|\mathcal R_i|\le d_i^2.
\]
两个投影均为同构，\(\mathcal R_i\) 是某个群同构 \(\Theta_i\) 的图。

由 (97)，\(\Theta_i\) 保持交换因子。又由生成条件，
\[
(\bigoplus_i\Theta_i)M\subseteq M'.
\]
两侧群阶相同，故为等号。

---

## 7.7 标号同构可以提升为局部酉

为完整性，证明这一提升不需要假设字母群为素数域向量空间。

固定一个局部保交换因子的同构 \(\Theta\)。

取源纯平移标号的目标 Weyl 像。这些像彼此交换。选择它们的共同单位本征向量，并分别除以对应的本征值，得到算符族 \(\widetilde X(a)\)。它们原本只在相位意义下满足群乘法；由于现在有共同固定向量，乘法中余下的相位必为一。因此
\[
\widetilde X(a)\widetilde X(b)=\widetilde X(a+b).
\]
对纯相位标号同样得到 \(\widetilde Z(\chi)\)。

由交换因子保持，
\[
\widetilde Z(\chi)\widetilde X(a)
=\chi(a)\widetilde X(a)\widetilde Z(\chi).
\]
取 \(\widetilde Z\) 的共同固定单位向量 \(v_0\)。那么
\[
\{\widetilde X(a)v_0:a\in B\}
\]
是具有互不相同的联合特征的一组正交单位向量，数目恰为局部维数。因此定义
\[
U|a\rangle=\widetilde X(a)v_0
\]
得到需要的局部酉，实现 \(\Theta\) 对全部 Weyl 标号的作用。

逐方提升之后，两份稳定子标号已经一致，带相位稳定子表示之间至多差一个标号子群上的特征。该特征可以延拓到全部标号群，并由非退化交换因子表示为某个 Pauli 算符的共轭作用。再作这一次逐方 Pauli 校正，两个稳定子群完全一致。

共同固定空间是一维，所以两个态精确局部酉等价。

定理 7 证毕。

---

# 8. 子群码的精确判据与五环的偶模数障碍

## 8.1 一个有限的代数判据

本节判定的是与**某个**同维子群码态局部酉等价的存在性，不预先指定目标字母群或码。设稳定子态满足 (74)。如果它与某个这样的子群码态局部酉等价，则由定理 7，有保交换因子的逐方群同构将其标号群送到
\[
C\oplus C^\perp.
\]

在目标标号群上考虑投影
\[
p_i(a,\chi)=(a,1).
\]
它满足
\[
p_i^2=p_i,
\tag{98}
\]
\[
\Omega_i(p_i u,v)\Omega_i(u,p_i v)=\Omega_i(u,v),
\tag{99}
\]
并且逐方组合 \(p=\bigoplus_i p_i\) 保持目标稳定子标号群。

将这些投影拉回源侧，即取 \(P_i=\Theta_i^{-1}p_i\Theta_i\)，得到：

**必要条件。** 存在逐方标号群自同态 \(P_i:P(B_i)\to P(B_i)\)，记 \(P=\bigoplus_iP_i\)，使得以下各式成立，其中 (101) 对每个 \(i\) 及所有 \(u,v\in P(B_i)\) 要求成立：
\[
P_i^2=P_i,\qquad P(M)\subseteq M,
\tag{100}
\]
\[
\Omega_i(P_i u,v)\Omega_i(u,P_i v)=\Omega_i(u,v).
\tag{101}
\]

这一条件实际上也是充分的。

设存在这样的 \(P_i\)。由幂等性，
\[
P(B_i)=\operatorname{im}P_i\oplus\ker P_i.
\]
将同属于像或同属于核的两个元素代入 (101)，可知这两个子群分别全迷向，即内部交换因子恒为一。

令 \(H_i=\operatorname{im}P_i\)、\(K_i=\ker P_i\)。由于二者分别全迷向且直和为整个非退化标号群，交换因子在二者之间的配对在两个变量上都非退化。因此两者分别嵌入对方的特征群，阶数相同，均为 \(|B_i|\)。具体地，
\[
h+z\longmapsto(h,\chi_z),\qquad
\chi_z(h')=\Omega_i(z,h'),
\quad h,h'\in H_i,\ z\in K_i,
\]
是到 \(P(H_i)\) 的保交换因子同构。

由于 \(P(M)\subseteq M\)，有 \(M=P(M)\oplus(1-P)M\)。在上述识别下令 \(C=P(M)\le\prod_iH_i\)，则全局交换性给出 \((1-P)M\subseteq C^\perp\)。又因 \(|M|=\prod_i|H_i|\)，两者阶数相等，故标号群恰为
\[
C\oplus C^\perp.
\]
由第 7.7 节的提升构造，源态局部酉等价于一个子群码态。

于是，对满足 (74) 的稳定子态，(100)—(101) 是一个可独立有限检查的充要判据。

---

## 8.2 五环图态保持标号群的全部逐方自同态

现在回到 (12)。

任一加法群自同态
\[
P_i:R^m\oplus R^m\to R^m\oplus R^m
\]
自动是 \(R\)-线性的，因为 \(R=\mathbb Z/N\mathbb Z\) 的标量作用来自整数重复加法。

写成分块形式
\[
P_i=\begin{pmatrix}A_i&B_i\\C_i&D_i\end{pmatrix}.
\]

如果 \(P(M)\subseteq M\)，那么对所有独立变量 \(x_i\in R^m\)，必须有
\[
\begin{aligned}
C_ix_i+D_i(x_{i-1}+x_{i+1})
&=A_{i-1}x_{i-1}+B_{i-1}(x_{i-2}+x_i)\\
&\quad+A_{i+1}x_{i+1}+B_{i+1}(x_i+x_{i+2}).
\end{aligned}
\tag{102}
\]

五个循环指标
\[
i-2,\ i-1,\ i,\ i+1,\ i+2
\]
互不相同。

比较 \(x_{i-2}\) 和 \(x_{i+2}\) 的系数，得到
\[
B_{i-1}=B_{i+1}=0.
\]
因此所有 \(B_i=0\)。

继续比较得
\[
C_i=0,\qquad D_i=A_{i-1}=A_{i+1}.
\]
由于模五的步长二遍历整个环，全部 \(A_i\) 相同。故有某个 \(m\times m\) 矩阵 \(A\) 满足
\[
\boxed{P_i=\operatorname{diag}(A,A)\quad\text{对所有 }i.}
\tag{103}
\]

该推导只使用模 \(N\) 上的加法线性恒等式，没有使用域上的消元，也没有要求任何块矩阵可逆。

---

## 8.3 偶数模数的矛盾

将 (103) 代入 (101)，选择
\[
u=(0,z),\qquad v=(x,0).
\]
由 (11)，得到
\[
\omega_N^{z^{\mathsf T}(A^{\mathsf T}+A)x}
=\omega_N^{z^{\mathsf T}x}
\qquad(\forall x,z).
\]
因此
\[
A+A^{\mathsf T}=I_m\pmod N.
\tag{104}
\]

比较对角元，
\[
2A_{jj}=1\pmod N.
\tag{105}
\]
当 \(N\) 为偶数且 \(m\ge1\) 时不可能。

甚至尚未使用幂等条件 \(P_i^2=P_i\)，矛盾就已出现。

结合定理 7，得到：

**定理 8（五环局部酉一致间隙）。** 对任意正偶数 \(N\)、任意 \(m\ge1\)，以及任意局部维数为 \(D=N^m\) 的五方有限阿贝尔子群码态 \(T_C\)，
\[
\boxed{
\max_{U_0,\ldots,U_4}
F\bigl((\bigotimes_iU_i)\Gamma_N^{\otimes m},T_C\bigr)
\le\frac78.
}
\tag{106}
\]

这里不需要预先假定目标单方满秩。高局部酉保真度本身就会由 (79) 迫使必要的约化最大混合。

---

# 9. 无催化局部滤波的统一保真度间隙

## 9.1 一般组合定理

先记录定理 6 和定理 7 的一般组合。

若稳定子态满足 (74)，则它也是 2-uniform。证明如下。

第 7.6 节已经说明各单方标号投影为满射，且没有单方非零稳定子。

若存在非零的两方稳定子 \(w\)，支撑为 \(\{i,j\}\)，则由第 \(i\) 方标号投影满射和非退化性，必有某个生成极小支撑 \(J\) 及 \(x\in M[J]\)，使得第 \(i\) 方的交换因子非平凡。

由于全局稳定子交换，必须有 \(j\in J\)。于是 \(w\) 支撑在 \(J\) 的真子集上，与极小性及 \(|J|\ge3\) 矛盾。

故所有两方约化最大混合。

**定理 9（一般稳定子滤波间隙）。** 设 \(k\ge2\)，源稳定子纯态 \(\psi\) 满足 (74)，目标 \(\eta\) 是同格式、各单方约化满秩的有限阿贝尔 Pauli 稳定子纯态。若两者不局部酉等价，则对任意逐方复线性映射，只要输出非零，其归一化向量 \(\varphi\) 都满足
\[
\boxed{
F(\varphi,\eta)\le1-\frac1{4k_*^2},
\qquad k_*=\max(k,5).
}
\tag{107}
\]

**证明。**

目标单方满秩，由引理 1，它是 1-uniform。

假设
\[
\partial(\varphi,\eta)\le\frac1{\sqrt{4k_*^2-1}}.
\tag{108}
\]

当 \(k_*=5\) 时，由 (69)，
\[
d_{\mathrm{LU}}(\varphi,\psi)\le1/\sqrt{15}.
\]
所以
\[
d_{\mathrm{LU}}(\eta,\psi)
\le\frac1{\sqrt{99}}+\frac1{\sqrt{15}}
<\frac{359}{1000}
<\sqrt{2-2\sqrt{7/8}}.
\tag{109}
\]

当 \(k_*\ge6\) 时，
\[
\frac1{\sqrt{4k_*^2-1}}<\frac{18}{35k_*}.
\]
故由 (68)，
\[
d_{\mathrm{LU}}(\eta,\psi)
\le\frac{1+\sqrt{5k_*/3}}{\sqrt{4k_*^2-1}}
\le\frac{1+\sqrt{10}}{\sqrt{143}}
<\frac{359}{1000}.
\tag{110}
\]
这里 \(\epsilon_{\mathrm q}\le\partial(\varphi,\eta)\)，且 \(1/\sqrt{4k_*^2-1}<18/(35k_*)\) 等价于 \(71k_*^2>324\)。(110) 中间的不等式可将分子分母同除以 \(k_*\)，此时分子递减而分母递增。为核对 (109) 的严格余量，有
\[
\frac1{\sqrt{99}}<\frac{1006}{10000},\qquad
\frac1{\sqrt{15}}<\frac{2583}{10000},\qquad
\left(1-\frac12\left(\frac{359}{1000}\right)^2\right)^2>\frac78.
\]

两种情形均与定理 7 矛盾。

因此 (108) 不成立。由 (2)，并用 \(s\mapsto s-s^2/4\) 在 \(0\le s\le2\) 上严格递增，写 \(M_0=4k_*^2\)，得到
\[
1-F(\varphi,\eta)>
\frac1{M_0-1}-\frac1{4(M_0-1)^2}
>\frac1{M_0}.
\]
证毕。

---

## 9.2 主命题及第一项推广

对五环态，引理 2 保证 (74)，第 8 节证明它不与任何同维子群码态局部酉等价。

应用定理 9，得到
\[
\boxed{
\sup_{\substack{A_i\in\operatorname{End}(\mathbb C^{N^m})\\
(\otimes_iA_i)\Gamma_N^{\otimes m}\ne0}}
\frac{|\langle T_C,(\bigotimes_i A_i)\Gamma_N^{\otimes m}\rangle|^2}
{\|(\bigotimes_i A_i)\Gamma_N^{\otimes m}\|_2^2}
\le\frac{99}{100}.
}
\tag{111}
\]

条件只是：

- \(N\) 为正偶数；
- \(m\ge1\)；
- \(T_C\) 是同维有限阿贝尔子群码态；
- \(T_C\) 的每个单方约化满秩。

取
\[
m=8t,\qquad C=L_N^{\,4t}
\]
其中 \(t\) 为任意正整数，\(C\) 为按方重排的直积码，则由 (6) 有 \(T_C=Y^{\otimes4t}\)，每方维数确为
\[
(N^2)^{4t}=N^{8t},
\]
且由 (30)，目标各单方乃至各两方约化均最大混合。

因此主命题成立，可取
\[
\boxed{c=\frac1{100}.}
\]

证明从始至终允许每方联合处理自己的全部拷贝，也没有使用滤波成功概率的正下界。由 (1)，每个这样的归一化输出到目标的调相向量距离至少为
\[
\sqrt{2-2\sqrt{99/100}}.
\]
故不仅不存在精确限制，也不存在相同资源量下使归一化输出按向量范数收敛到目标的滤波序列。

---

## 9.3 两个必要的范围说明

### 满秩目标的推广仅适用于间隙，不适用于全谱相等

取 \(D=N^m\)，考虑全对角子群码
\[
\mathrm{GHZ}_D=D^{-1/2}\sum_{j=1}^D|j,j,j,j,j\rangle.
\]
它的单方约化均最大混合。

然而在任一两方对三方的切割上，它的秩是 \(D\)，而 \(X^{\otimes m}\) 的秩是 \(D^2\)。

非平凡切割的矩阵秩本身就是普通谱点。因此二者不可能全谱相等。

### 去掉目标单方满秩条件，滤波间隙为假

取子群 \(C=\{0\}\)，目标是固定乘积态。五环态具有非零计算基振幅，逐方秩一映射即可精确输出该目标。

所以单方满秩对于正向任意子群码目标的推广不可删除。

---

## 9.4 反向滤波也有间隙

事实上，对于任意正偶数 \(N\)、正整数 \(m\) 和局部维数为 \(D=N^m\) 的任意五方有限阿贝尔子群码态 \(T_C\)，反过来以 \(T_C\) 为源，经逐方方阵滤波所得的任意非零输出归一化后，与 \(X^{\otimes m}\) 的平方保真度同样至多为 \(99/100\)。这个方向不要求 \(T_C\) 单方满秩。

若 \(T_C\) 不是 2-uniform，则由 (4)，存在某个两方切割，使得其秩至多为 \(D^2/2\)。滤波不增加切割秩，而目标在该切割最大混合，故平方保真度至多为 \(1/2\)。

若 \(T_C\) 是 2-uniform，则对源 \(T_C\) 使用定理 6，以 \(X^{\otimes m}\) 为 1-uniform 参考态；再利用 (106) 的局部酉距离下界，重复 (109) 即得同一 \(99/100\) 上界。

特别地，
\[
Y^{\otimes b}\longrightarrow X^{\otimes2b}
\]
在无催化归一化局部滤波模型中也有统一间隙。

---

# 10. 精确限制的完整整数判据与渐近速率

本节进一步解决额外拷贝的成本。以下 \(N\) 仍为正偶数。

## 10.1 图态的矩阵参数化

对任意对称矩阵 \(S\in R^{r\times r}\)，定义
\[
\mathcal G(S)=N^{-5r/2}
\sum_{x_0,\ldots,x_4\in R^r}
\omega_N^{\sum_i x_i^{\mathsf T}Sx_{i+1}}
|x_0,\ldots,x_4\rangle.
\tag{112}
\]
有
\[
\mathcal G(S\oplus T)\simeq_{\mathrm{LU}}
\mathcal G(S)\otimes\mathcal G(T).
\]

令
\[
J=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
\]
逐方将 (10) 的第二个寄存器傅里叶变换，得到
\[
X=\mathcal G([1]),\qquad
\overline X=\mathcal G([-1]),\qquad
Y\simeq_{\mathrm{LU}}\mathcal G(J).
\tag{113}
\]

下面使用一个基本的局部限制构造。

给定对称矩阵 \(T\in R^{s\times s}\)。若有矩阵 \(M_i\in R^{r\times s}\)，作为 \(R^s\to R^r\) 的函数均单射，且
\[
M_i^{\mathsf T}SM_{i+1}=T
\quad(0\le i<5),
\tag{114}
\]
则
\[
\mathcal G(S)\ge\mathcal G(T).
\]
具体地，第 \(i\) 方只保留形如 \(|M_i y\rangle\) 的基向量，并将其送到 \(|y\rangle\)，其余基向量送到零。

代入 (112)，输出为 \(N^{-5(r-s)/2}\mathcal G(T)\)，非零标量可吸收。若 \(T\) 在 \(R\) 上可逆，则 (114) 本身就保证单射性：\(M_i y=0\) 蕴含 \(Ty=M_{i-1}^{\mathsf T}SM_i y=0\)，从而 \(y=0\)。

五环存在三着色，例如依次赋色
\[
1,2,1,2,3.
\]
因此，只需构造三个矩阵，使任意两个不同颜色的交叉乘积均为 \(T\)。

下面所有矩阵恒等式都在整数上成立，因而可以模任意 \(N\) 使用。

---

## 10.2 三个基本限制

### 限制一：\(Y\ge X\)

取
\[
u_1=\binom10,\qquad
u_2=\binom01,\qquad
u_3=\binom11.
\]
任意两个不同的 \(u_i,u_j\) 满足
\[
u_i^{\mathsf T}Ju_j=1.
\]
由 (114)，
\[
\boxed{Y\ge X.}
\tag{115}
\]
因为 \(Y\) 为实张量，对局部映射系数取共轭也得到
\[
Y\ge\overline X.
\tag{116}
\]

### 限制二：\(X^{\otimes3}\ge Y\)

取
\[
M_1=
\begin{pmatrix}1&0\\0&1\\0&0\end{pmatrix},
\quad
M_2=
\begin{pmatrix}0&1\\1&0\\1&-1\end{pmatrix},
\quad
M_3=
\begin{pmatrix}0&1\\1&0\\-1&1\end{pmatrix}.
\]
直接相乘，
\[
M_i^{\mathsf T}M_j=J\qquad(i\ne j).
\]
由于 \(J\) 可逆，这也保证每个 \(M_i\) 单射。

所以
\[
\boxed{X^{\otimes3}\ge Y,\qquad
\overline X^{\otimes3}\ge Y.}
\tag{117}
\]

### 限制三：\(Y^{\otimes2}\ge X^{\otimes3}\)

令 \(J_4=J\oplus J\)，并取
\[
A=
\begin{pmatrix}
1&0&1\\
0&-1&-1\\
0&0&1\\
0&0&1
\end{pmatrix},
\qquad
u=\begin{pmatrix}-1\\1\\0\\-1\end{pmatrix},
\qquad
v=\begin{pmatrix}-1\\1\\-1\\0\end{pmatrix}.
\]
设 \(\mathbf1=(1,1,1)^{\mathsf T}\)，定义
\[
B=A+u\mathbf1^{\mathsf T},
\qquad
C=A+v\mathbf1^{\mathsf T}.
\]

逐项计算得
\[
A^{\mathsf T}J_4A=I_3-\mathbf1\mathbf1^{\mathsf T},
\]
\[
A^{\mathsf T}J_4u=A^{\mathsf T}J_4v=\mathbf1,
\qquad
u^{\mathsf T}J_4v=-1.
\]
因此
\[
A^{\mathsf T}J_4B
=A^{\mathsf T}J_4C
=B^{\mathsf T}J_4C=I_3.
\]
再次应用 (114)，得到
\[
\boxed{
Y^{\otimes2}\ge X^{\otimes3},
\qquad
Y^{\otimes2}\ge\overline X^{\otimes3}.
}
\tag{118}
\]

这些构造使用的都是逐方线性映射，而不是跨方求解约束。

---

## 10.3 任意整数份数的正向限制

为简洁起见，以下将张量积写作乘积，将次幂写作 \(X^r,Y^r\)。

由 (18) 及其共轭，
\[
X^2\overline X\simeq_{\mathrm{LU}}XY,
\qquad
X\overline X^2\simeq_{\mathrm{LU}}\overline X Y,
\tag{119}
\]
并且
\[
X^4\simeq_{\mathrm{LU}}\overline X^4.
\tag{120}
\]

由 (117)，
\[
X^3\ge Y.
\]

其次，
\[
X^5\simeq_{\mathrm{LU}}X\overline X^4
\simeq_{\mathrm{LU}}Y\overline X^3
\ge Y^2.
\tag{121}
\]

再次，
\[
X^7\simeq_{\mathrm{LU}}X^3\overline X^4
\simeq_{\mathrm{LU}}Y^3\overline X
\ge Y^3.
\tag{122}
\]
第二个等价使用一份 \(\overline X\) 催化三个 \(X\overline X\) 对；最后把非零的额外因子收缩掉。

对任意正整数 \(b=4q+r\)，其中 \(q\ge0\)、\(0\le r\le3\)，由 (24) 和上述三个剩余情形，得到下式。这里及第 10.4 节在 \(q=0\) 时，(24) 的相应步骤仅表示恒等变换 \(X\simeq_{\mathrm{LU}}X\)。
\[
X^{2b+1}
=X^{8q+1}X^{2r}
\simeq_{\mathrm{LU}}Y^{4q}X^{2r+1}
\ge Y^b.
\]
当 \(r=0\) 时只需收缩最后一份 \(X\)。

因此
\[
\boxed{X^{2b+1}\ge Y^b\quad(b\ge1).}
\tag{123}
\]

---

## 10.4 任意整数份数的反向限制

由 (115)、(118)，有
\[
Y\ge X,\qquad Y^2\ge X^3.
\]
由 (118) 中的第二个限制和 (121) 中的精确等价部分，
\[
Y^3\ge Y\overline X^3\simeq_{\mathrm{LU}} X^5.
\tag{124}
\]
再由 (116)、(119)、(120)，
\[
Y^4\ge\overline X Y^3
\simeq_{\mathrm{LU}}X^3\overline X^4
\simeq_{\mathrm{LU}}X^7.
\tag{125}
\]

对任意 \(a=4q+r\)，取 \(1\le r\le4\)，先将 \(Y^r\) 限制为 \(X^{2r-1}\)。其中至少有一份 \(X\)，可以用来逆向使用 (24)，故
\[
Y^a
\ge Y^{4q}X^{2r-1}
\simeq_{\mathrm{LU}}X^{8q+2r-1}.
\]
即
\[
\boxed{Y^a\ge X^{2a-1}\quad(a\ge1).}
\tag{126}
\]

---

## 10.5 完整判据及其必要性

若 \(a<2b\)，则从 \(X^a\) 经任意逐方映射所得张量，在单方切割上的秩至多为 \(N^a\)，而 \(Y^b\) 的相应约化是维数 \(N^{2b}\) 的最大混合态。

因此归一化输出的平方保真度至多为
\[
N^{a-2b}\le\frac12.
\tag{127}
\]
若 \(a=2b\)，由 (111) 得上界 \(99/100\)。

反向若 \(2a<b\)，同样由第 1.1 节的切割秩界得到平方保真度至多 \(N^{2a-b}\le1/2\)；若 \(2a=b\)，则由第 9.4 节得到上界 \(99/100\)。

反之，在 (123)、(126) 给出的限制中，任何多余的非零张量因子都可以逐方取一个非零坐标并吸收标量。因此正向 \(a\ge2b+1\) 或反向 \(b\le2a-1\) 时均有相应的精确限制。

结合 (123)、(126)，得到：

**定理 10（完整整数转换判据）。** 对任意正偶数 \(N\) 和正整数 \(a,b\)，
\[
\boxed{
\begin{array}{rcl}
X^a\ge Y^b&\Longleftrightarrow&a\ge2b+1,\\[2mm]
Y^a\ge X^b&\Longleftrightarrow&2a\ge b+1.
\end{array}}
\tag{128}
\]
两行左侧分别换成“存在从所列源到所列目标格式的逐方线性映射，其输出非零、归一化后的平方保真度严格大于 \(99/100\)”时，右侧的充要条件均不变。

---

## 10.6 渐近速率

固定 \(N\)。对非零单位张量 \(U,V\)，以输出份数除以输入份数计速率：精确速率是所有满足 \(U^{\otimes a}\ge V^{\otimes b_a}\) 的非负整数序列 \((b_a)_{a\ge1}\) 所给出的 \(\liminf_{a\to\infty}b_a/a\) 的上确界。近似速率则要求存在相应的逐方线性映射序列，输出非零且归一化后与 \(V^{\otimes b_a}\) 的平方保真度趋于一。两个定义都不附加催化剂。

近似序列的平方保真度最终严格大于 \(99/100\)，故 (128) 对其正输出份数给出与精确限制相同的最终上界；反向的速率下界由精确构造直接达到。两种速率均为
\[
\boxed{
R(X\to Y)=\frac12,\qquad
R(Y\to X)=2.
}
\tag{129}
\]
精确限制和归一化保真度趋于一的近似限制具有相同速率。

具体地，正向最大精确输出份数为
\[
\left\lfloor\frac{a-1}{2}\right\rfloor,
\]
反向为 \(2a-1\)。

若改按以下资源块
\[
\mathcal A=X^8,\qquad\mathcal B=Y^4
\]
计数，则
\[
R(\mathcal A\to\mathcal B)
=R(\mathcal B\to\mathcal A)=1.
\]

但对每一个正整数 \(t\)，从 \(t\) 块到 \(t\) 块的无催化近似转换均有统一间隙；从 \(t+1\) 块到 \(t\) 块则可以精确完成。

因此，本题同时存在以下三个不同层次的结论：
\[
\begin{array}{c|c}
\text{资源模型}&\text{结论}\\ \hline
\text{额外一份 }X\text{，必须归还}&
X^{8t}X\simeq_{\mathrm{LU}}Y^{4t}X\\
\text{无催化、匹配份数}&
\text{归一化平方保真度}\le99/100\\
\text{按块计数，允许 }o(t)\text{ 个额外输入块的渐近速率}&
\text{双向均为 }1
\end{array}
\]

这不是通常的渐近谱比较定理所能直接推出的有限份数结论。

---

# 11. 一般刚性估计关于方数的最优幂次

本节证明定理 5、6 中关于 \(k\) 的幂次不能统一降低。

为便于比较，令
\[
D_h=\left(\sum_i h_i^2\right)^{1/2},
\qquad h_{\max}=\max_i h_i,
\]
其中 \(h_i=h(p_i,q_i)\)，量子情形则分别使用 (66) 的 \(D_{\mathrm q}\) 和 \(h_{\max}^{\mathrm q}\)。参考距离 \(d\) 在经典情形为 \(h(q,r)\)，其中 \(r_i=p_i\)；在量子情形为 \(\partial(\varphi,\eta)\)，其中 \(\eta\) 是同格式的 1-uniform 单位纯态。

将要证明的幂次如下。

| 比较对象 | 全局最优量级 | 小误差区域最优量级 |
|---|---:|---:|
| \(D_h\) | \(k\) | \(\sqrt{k}\) |
| \(h_{\max}\) | \(k^{3/2}\) | \(k\) |
| \(d\) | \(k\) | \(\sqrt{k}\) |

表中量级指 \(k\to\infty\) 时，分子为经典联合 Hellinger 距离 \(H_0\)，或量子情形中**已经优化全部局部酉之后**的 \(d_{\mathrm{LU}}(\varphi,\psi)\)，分母为相应行中非零比较量的比值上确界的量级。上确界遍及定理 5 或定理 6 允许的全部有限维实例；比较 \(d\) 时也遍及合格参考分布或参考纯态。

小误差区域按行分别可取
\[
D_h<\frac{36}{175k_*},\qquad
h_{\max}<\frac{36}{175k_*\sqrt{k}},\qquad
d<\frac{18}{35k_*},
\]
以及相应的量子条件。这些充分条件分别由 (37)、(68) 及 \(D_h\le\sqrt{k}\,h_{\max}\) 得到。下界构造可在固定方数后使三个误差同时任意小。

以下下界说明幂次最优，不声称数值常数最优。

---

## 11.1 全局下界：稀有支撑面

令 \(k=2n\)，\(n\ge4\)。有两个各含 \(n\) 个二元坐标的块，分别记块内的 \(1\) 的数量为 \(U,V\)。给定数量后，在两个块中独立均匀选择相应位置。

先令 \(U,V\) 独立同分布，
\[
\Pr(U=n)=\frac1{(n-1)^2},\qquad
\Pr(U=1)=1-\frac1{(n-1)^2}.
\]
记
\[
\theta=\frac1{n-1}.
\]
则
\[
\mathbb EU=n\theta,\qquad
\mathbb E[U(U-1)]=n(n-1)\theta^2.
\]
所以每位取一的概率为 \(\theta\)，同块任意两位同时取一的概率为 \(\theta^2\)，跨块两位也独立。

定义有符号测度
\[
\nu=\delta_0-\frac{2n}{n-1}\delta_1
+\frac n{n-2}\delta_2
-\frac2{(n-1)(n-2)}\delta_n.
\]
直接代入得
\[
\int1\,d\nu=\int x\,d\nu=\int x(x-1)\,d\nu=0.
\tag{130}
\]

令
\[
\varepsilon=n^{-5}
\]
并将原数量分布修改为
\[
p=p_{\mathrm{init}}
+\varepsilon\bigl((1-\theta)\delta_1\otimes\nu
+\theta\nu\otimes\delta_n\bigr).
\tag{131}
\]

负质量修正只落在原有正质量支撑上，单点负修正的绝对值至多为 \(3\varepsilon\)。原支撑最小质量为 \((n-1)^{-4}>3n^{-5}\)，所以新分布非负。

由 (130)，两个块各自的一、二阶阶乘矩以及混合矩 \(\mathbb EUV\) 均不变。因此细化到具体位置之后，\(p\) 仍然两两独立。

考虑加性代价
\[
nU+V.
\]
其在 \(p\) 支撑上的最小值是 \(n\)，恰在
\[
\mathcal F=\{(1,0),(0,n)\}
\]
上取得。两点质量分别为
\[
\varepsilon(1-\theta),\qquad\varepsilon\theta.
\]

用权重
\[
q_\lambda\propto p\,e^{-\lambda(nU+V)}
\]
作乘积倾斜。固定 \(n\)，当 \(\lambda\to\infty\) 时，
\[
q_\lambda\longrightarrow q_\infty=p(\cdot\mid\mathcal F).
\]
因此
\[
h(p,q_\infty)^2=2-2\sqrt\varepsilon.
\tag{132}
\]

第二块的单方边缘仍为 \(\theta\)，第一块的单方概率变为
\[
\theta'=\frac{1-\theta}{n}
=\frac{n-2}{n(n-1)}.
\]
于是
\[
\theta-\theta'=\frac2{n(n-1)}.
\]
两个 Bernoulli 分布的 Hellinger 距离满足
\[
\begin{aligned}
h^2
&=\frac{(\theta-\theta')^2}
{(\sqrt\theta+\sqrt{\theta'})^2}\\
&\quad+
\frac{(\theta-\theta')^2}
{(\sqrt{1-\theta}+\sqrt{1-\theta'})^2}
=(1+o(1))n^{-3}.
\end{aligned}
\]
故
\[
h_{\max}=\Theta(n^{-3/2}),\qquad
D_h=\Theta(n^{-1}).
\tag{133}
\]
而 (132) 的左侧趋于常数，得到所需的全局两个边缘下界。

### 构造相同边缘的近参考分布

令 \(s\) 是满足 \(U=n\)、第二块每位概率仍为 \(\theta\) 的分布，例如让 \(V\) 使用修改前的数量分布。

取
\[
\delta=\frac{2}{(n-1)^2+1},\qquad
r=(1-\delta)q_\infty+\delta s.
\tag{134}
\]
第一块每位的取一概率为
\[
(1-\delta)\theta'+\delta=\theta,
\]
第二块也保持 \(\theta\)。所以 \(r_i=p_i\)。

两个混合分量支撑不交，故
\[
h(q_\infty,r)^2=2-2\sqrt{1-\delta}
=\Theta(n^{-2}).
\tag{135}
\]
由此得到全局 \(H_0/d=\Omega(k)\)。

上述极限并非要求无限权重真的实现转换。对每个固定 \(n\)，取足够大的有限 \(\lambda\)，使
\[
h(q_\lambda,q_\infty)<n^{-3},
\]
即可用严格正的有限权重保留所有下界量级。事实上，由第 5 节开头的边缘收缩性和三角不等式，替换 \(q_\infty\) 为 \(q_\lambda\) 使 \(H_0,d,h_{\max}\) 各改变至多 \(n^{-3}\)，使 \(D_h\) 改变至多 \(\sqrt{2n}\,n^{-3}\)。又由 (133)、(135) 前的具体计算，\(kD_h\to2\)、\(k^{3/2}h_{\max}\to2^{3/2}\)、\(kd\to2\sqrt2\)，故这个全局例子并不落入表中规定的小误差区域。

---

## 11.2 将经典例子提升为量子局部酉下界

经典 \(h(p,q)\) 很大本身并不能证明到局部酉轨道的距离很大。必须防止局部酉重新排列或混合系数。

下面给出一个统一提升构造。

假设 \(k\ge8\)，\(p\) 是有限字母表上的两两独立分布，各坐标的源边缘概率均为有理数，\(q\ll p\)，且 \(r_i=p_i\)。这里也允许 \(q\) 是乘积倾斜的极限；实际滤波的实现只对具有 (35) 形式的 \(q\) 主张。取共同分母 \(M\)，把第 \(i\) 方符号 \(a\) 独立均匀细分为
\[
M p_i(a)
\]
个子字母，零概率字母删除。对 \(p,q,r\) 使用相同的条件细分规则。

细分后：

- \(p\) 的每个单方在 \(M\) 个字母上均匀；
- \(p\) 仍两两独立；
- 各种联合和单方 Hellinger 距离均不变。

记细分后的分布为 \(\widetilde p,\widetilde q,\widetilde r\)，细分词为 \(w\)，三者支撑的并为 \(\mathcal W\)。选定 \(\mathcal L\subseteq\mathcal W\)；若用粗字母上的事件指定 \(\mathcal L\)，均指该事件在 \(\mathcal W\) 中的原像，并简记 \(p(\mathcal L)=\widetilde p(\mathcal L)\)，其他分布同理。取足够大的素数 \(Q\ge\max\{k,|\mathcal W|\}\)，使得可以给所有需要编码的词赋予互异的
\[
c_w\in\mathbb F_Q,
\]
并选取 \(k\) 个互异评价点 \(t_i\in\mathbb F_Q\)。

条件于 \(w\)，取随机多项式
\[
f_w(T)=c_wT^3+bT^2+uT+v,
\tag{136}
\]
其中 \(u,v\) 独立均匀；若 \(w\in\mathcal L\)，令 \(b=0\)，否则 \(b\) 也独立均匀。

第 \(i\) 方收到
\[
(w_i,f_w(t_i)).
\]

对所得联合分布取正平方根作为复纯态振幅，分别记为
\[
\Psi(p),\quad\Psi(q),\quad\Psi(r).
\]

有以下性质。

**第一，源态是 2-uniform。**

条件于 \(w,b\)，任意两点评价值由 \((u,v)\) 经可逆仿射映射得到，故两个附加标签独立均匀。

任意四个评价值唯一确定次数至多为三的多项式，因为相应 Vandermonde 行列式是四个互异评价点两两之差的乘积，非零。因而可恢复 \(c_w\)、\(w\) 及全部随机系数。任意两方的补集至少含四方，所以两个不同的完整基词不可能在该补集上相同。取偏迹时因此不会产生非对角项。这个对角性论证同样适用于 \(\Psi(q),\Psi(r)\)。

于是 \(\Psi(p)\) 的两方约化确实是最大混合态，而不只是其对角元均匀。

**第二，乘积倾斜仍由逐方正对角滤波实现。**

只需在粗字母对应的全部细分字母及附加标签上乘以相同幅度权重 \(\sqrt{w_i(a)}\)。

**第三，边缘距离和参考距离保持。**

因为三种分布的条件标签机制完全相同，
\[
\|\Psi(q)-\Psi(r)\|_2=h(q,r),
\]
且因振幅非负，上式左侧也等于 \(\partial(\Psi(q),\Psi(r))\)。各单方约化对角：在第 \(i\) 方，粗字母 \(a\) 对应的每个细分字母与评价值组合，在 \(\Psi(q)\) 中的对角概率为
\[
\frac{q_i(a)}{Mp_i(a)Q}.
\]
对 \(p_i(a)>0\) 的各个 \(a\) 分别累加平方根差，得到量子 Hellinger 偏差恰为 \(h(p_i,q_i)\)。若 \(r_i=p_i\)，则 \(\Psi(r)\) 是 1-uniform。

**第四，施密特秩给出优化局部酉之后的下界。**

选择一个两侧各至少有四方的切割。四点评价可恢复整个词，所以该切割两侧的完整词均不重复，正平方根系数就是一组施密特系数。

设 \(N_{\mathcal L}\) 是 \(\mathcal L\) 内需要编码的细分词数。

这里称一个态支撑于 \(\mathcal L\)，是指它属于由 \(w\in\mathcal L\) 及 (136) 允许的标签共同给出的完整基词的线性张成。对每个这样的 \(w\)，只有 \(Q^2\) 种标签选择，故支撑于 \(\mathcal L\) 的归一化态在该切割上的秩至多为
\[
N_{\mathcal L}Q^2.
\]
而源态在 \(\mathcal L\) 外的未重新归一化部分，每个施密特系数为 \(\sqrt{\widetilde p(w)}\,Q^{-3/2}\le Q^{-3/2}\)，因为此时有三个独立均匀的随机系数。

因此，对任意支撑于 \(\mathcal L\) 的此类单位态 \(\zeta\)，以及任意逐方酉 \(U_i\)，
\[
\boxed{
|\langle\zeta,(\bigotimes_iU_i)\Psi(p)\rangle|
\le\sqrt{p(\mathcal L)}
+\sqrt{\frac{N_{\mathcal L}}Q}.
}
\tag{137}
\]

证明是把源态分成 \(\mathcal L\) 内外两部分。第一部分直接用其范数；第二部分将其一侧投影到 \(\zeta\) 的施密特支撑，投影秩至多为 \(N_{\mathcal L}Q^2\)，故投影范数至多为
\[
\sqrt{N_{\mathcal L}Q^2}\,Q^{-3/2}.
\]
局部酉不改变这个切割的施密特系数，所以界对所有局部酉一致。

对第 11.1 节取
\[
\mathcal L=\mathcal F.
\]
则 \(p(\mathcal L)=n^{-5}\)。取足够大的 \(Q\)，使第二项至多为 \(n^{-2}\)，便得到
\[
\sup_{U_i}
|\langle\Psi(q_\infty),(\bigotimes_iU_i)\Psi(p)\rangle|
\le n^{-5/2}+n^{-2}.
\]
因此
\[
d_{\mathrm{LU}}(\Psi(q_\infty),\Psi(p))
\ge\sqrt2-o(1).
\tag{138}
\]

对每个 \(n\)，可在同一套细分及标签下选取第 11.1 节的有限 \(\lambda\)，此时
\[
\|\Psi(q_\lambda)-\Psi(q_\infty)\|_2
=h(q_\lambda,q_\infty)<n^{-3}.
\]
到固定轨道的距离是 1-Lipschitz 的，故 (138) 的下界量级仍然成立。这就得到量子情形的全部三个全局匹配下界。

对奇数 \(k=2n+1\)，在编码前给 \(p,q_\lambda,q_\infty,r\) 同时补一个独立均匀坐标，其滤波权重为一，并将该坐标纳入 \(w\) 的编码。事件 \(\mathcal F\) 忽略附加坐标。经典距离不变，重新选取充分大的 \(Q\) 后，(137) 给出的量子下界量级也不变。

---

## 11.3 小误差区域的下界

令 \(k=4n\)，\(n\ge2\)。有 \(n\) 个标记位和 \(3n\) 个开关位；开关位分成 \(n\) 个互不相交的三元组。

固定 \(n\)，取充分小的正有理数 \(u\)，令
\[
b=\frac{u^{n+2}}{n^2}.
\]

定义下列源分布 \(p\)，其中概率均为**每个具体词**的概率，未指定的位取零，未列出的词概率为零。本节及第 11.4 节的 \(O_n\)、\(o_n\) 均指固定 \(n\) 后令 \(u\downarrow0\)，允许误差界依赖 \(n\)。

| 开启的开关 | 取一的标记 | 每词概率 |
|---|---|---:|
| 一个完整三元组 | 全部 | \(b^2\) |
| 两个不同组各一个 | 无 | \(b^2\) |
| 单个 | 单个 | \(bu-b^2\) |
| 单个 | 无 | \(b-(3n-2)b^2-n(bu-b^2)\) |
| 无 | 全部 | \(u^2-nb^2\) |
| 无 | 单个 | \(u-u^2-3n(bu-b^2)\) |
| 无 | 无 | 剩余质量 |

固定 \(n\)，当 \(u\downarrow0\) 时，各行概率均为正，最后一行概率趋于一。

一个固定开关分别出现在：

- 一个完整三元组词中；
- \(3n-3\) 个跨组双开关词中；
- \(n\) 个单开关单标记词中；
- 一个单开关无标记词中。

故其概率为 \(b\)。同样逐项相加，每个标记概率为 \(u\)。

两个标记同时取一的概率为
\[
nb^2+(u^2-nb^2)=u^2.
\]
两个开关同时开启的概率，不论是否同组，均为 \(b^2\)。一个标记和一个开关同时取一的概率为
\[
b^2+(bu-b^2)=bu.
\]
因此源分布两两独立。

令每个取一标记的概率权为 \(u\)，每个开启开关的概率权为
\[
\frac{u}{nb}.
\]
其他权重为一。

完整三元组对应的每个词的未归一化输出质量为
\[
b^2u^n\left(\frac{u}{nb}\right)^3
=\frac un.
\]
单开关无标记的每个词的未归一化质量为
\[
\frac un+O_n(u^2).
\]
表中第二、三、五、六行的每词未归一化质量依次为
\[
\frac{u^2}{n^2},\qquad
\frac{u^2(u-b)}n,\qquad
u^n(u^2-nb^2),\qquad
u\bigl(u-u^2-3n(bu-b^2)\bigr).
\]
故除完整三元组词、单开关无标记词以及全零词外，其余各行输出总质量为 \(O_n(u^2)\)。

原分布的全零词质量为
\[
1-nu+O_n(u^2).
\]
所以归一化因子为
\[
1+(4-n)u+O_n(u^2),
\]
且输出全零词质量为
\[
1-4u+O_n(u^2).
\]

每个标记的输出概率为
\[
u+O_n(u^2),
\]
每个开关的输出概率为
\[
\frac{2u}{n}+O_n(u^2).
\]

每个标记的 Bernoulli 参数从 \(u\) 变为 \(u+O_n(u^2)\)，故其 Hellinger 距离平方为 \(O_n(u^3)\)。每个开关的原参数 \(b=o_n(u)\)，故其 Hellinger 距离平方为 \(2u/n+o_n(u)\)。由此
\[
D_h^2=6u+o_n(u),
\qquad
h_{\max}^2=\frac{2u}{n}+o_n(u).
\tag{139}
\]

对联合 Hellinger 距离，原分布中的单标记无开关词给出 \(nu+o_n(u)\)，而输出中的完整三元组和单开关无标记词分别给出 \(u+o_n(u)\)、\(3u+o_n(u)\)。其他项为 \(o_n(u)\)。故
\[
H_0^2=(n+4)u+o_n(u).
\tag{140}
\]

构造参考分布 \(r\)：全部标记同步，以概率 \(u\) 同时为一；全部开关同步，以概率 \(b\) 同时开启，两组独立。

则 \(r_i=p_i\)。记 \(q_0\) 为输出全零词质量，\(q_A\) 为输出中全部标记取一且无开关的词质量。由于 \(n\ge2\)，\(q\) 不含全部开关同步开启的词，故
\[
\sum_z\sqrt{q(z)r(z)}
=\sqrt{1-b}\left(\sqrt{(1-u)q_0}+\sqrt{u q_A}\right).
\]
由 \(q_0=1-4u+O_n(u^2)\) 和 \(q_A=O_n(u^{n+2})\)，右侧为 \(1-5u/2+o_n(u)\)，所以
\[
d^2=5u+o_n(u).
\tag{141}
\]

由于先固定 \(n\) 再令 \(u\downarrow0\)，可以使 \(D_h,d,h_{\max}\) 任意小，尤其落入定理 5 的小误差区域。

由 (139)—(141)，
\[
\frac{H_0}{D_h}=\Omega(\sqrt n),\qquad
\frac{H_0}{d}=\Omega(\sqrt n),\qquad
\frac{H_0}{h_{\max}}=\Omega(n).
\tag{142}
\]

---

## 11.4 小误差下界的量子实现

对第 11.3 节的分布使用第 11.2 节的细分和多项式标签构造。取
\[
\mathcal L=
\{\text{全零词，或至少开启一个开关的词}\}.
\]

则
\[
p(\mathcal L^c)=nu+O_n(u^2),
\qquad
q(\mathcal L^c)=O_n(u^2).
\]
将输出截到 \(\mathcal L\) 并重新归一化，得到 \(\zeta\)，有
\[
\|\Psi(q)-\zeta\|_2=O_n(u).
\]

取足够大的 \(Q\)，使
\[
\sqrt{N_{\mathcal L}/Q}\le u^2.
\]
由 (137)，
\[
\sup_{U_i}
|\langle\zeta,(\bigotimes_iU_i)\Psi(p)\rangle|
\le\sqrt{1-nu+O_n(u^2)}+u^2.
\]
故
\[
\begin{aligned}
d_{\mathrm{LU}}(\Psi(q),\Psi(p))
&\ge
\sqrt{2-2\sqrt{1-nu+O_n(u^2)}-2u^2}
-O_n(u)\\
&\ge\sqrt{nu}\,(1-o_n(1)).
\end{aligned}
\tag{143}
\]

各单方量子 Hellinger 偏差及到 \(\Psi(r)\) 的向量距离分别仍由 (139)、(141) 给出。

这证明小误差区域的三个幂次下界在优化局部酉之后仍成立。具体地，对每个 \(n\) 先取足够小的正有理数 \(u\)，使三个误差进入所需区域，并使 (139)、(141)、(143) 中各首项的相对误差小于 \(1/n\)，再选取满足标签数及 (137) 误差要求的 \(Q\)。这样可沿 \(n\to\infty\) 得到统一的下界常数。对于不被四整除的方数，在多项式编码前按第 11.2 节的方法添加至多三个独立均匀坐标，事件 \(\mathcal L\) 只依赖原来的 \(4n\) 个坐标。

由此，第 11 节开头表格中的六个幂次全部得到匹配。

---

# 12. 进一步推广与假设边界

## 12.1 围长至少五的图态

五环的代数障碍可以推广。

**推论 11。** 设 \(G\) 是有限、连通、非二分、最小度至少为二、围长至少为五的简单图，有 \(k\) 个顶点。定义
\[
\Gamma_{G,N}
=N^{-k/2}\sum_{x\in R^k}
\omega_N^{\sum_{\{i,j\}\in E(G)}x_ix_j}|x\rangle.
\]
对任意偶数 \(N\ge2\)、任意正整数 \(m\)，以按顶点分组的 \(\Gamma_{G,N}^{\otimes m}\) 为源，各方维数为 \(N^m\)。对任意逐方同维复线性映射，只要输出非零，归一化后与任意同维、各单方约化满秩的有限阿贝尔子群码态的平方保真度至多为
\[
1-\frac1{4k^2}.
\]

**证明。**

将 \(G\) 也记作该图的邻接矩阵。与 (8)—(12) 相同，按顶点分组后的稳定子标号群为
\[
M=\{(x,Gx):x\in(R^m)^k\},\qquad
(Gx)_i=\sum_{j\in N(i)}x_j.
\]

对每个顶点 \(i\)，考虑闭邻域
\[
J_i=\{i\}\cup N(i).
\]
若稳定子支撑包含于 \(J_i\)，则对任意 \(j\in N(i)\)，选择另一个邻点 \(w\in N(j)\setminus\{i\}\)。最小度条件保证这样的 \(w\) 存在。

无三角形保证 \(w\notin J_i\)，无四环保证 \(w\) 不同时邻接 \(i\) 的另一个邻点。

因此 \(w\) 处的相位标号为零迫使 \(x_j=0\)。所有邻点的 \(x_j\) 均为零，只剩 \(x_i\) 自由。

所以 \(J_i\) 是极小支撑，所有这些支撑上的稳定子生成全部标号群，满足 (74)。

再考虑保持图态标号群的逐方自同态。由一般化的 (102)，对任何二步路径 \(i-j-w\)，比较外部变量 \(x_w\) 的系数。无三角形、四环保证只出现一个 \(B_jx_w\)，故 \(B_j=0\)。继而所有 \(C_i=0\)，且每条边 \(ij\) 满足
\[
D_i=A_j,\qquad D_j=A_i.
\]
连通且非二分保证任意两个顶点之间存在偶长度游走，于是所有 \(A_i,D_i\) 为同一矩阵 \(A\)。

条件 (101) 再次要求
\[
A+A^{\mathsf T}=I,
\]
与偶数模数矛盾。

应用定理 9 即得结论。证毕。

特别地，所有长度至少五的奇环都适用。

非二分条件不能省略。若图有二分集 \(V_1,V_2\)，以 \(H\) 记从 \(V_1\) 到 \(V_2\) 的邻接块，则相位指数为 \(x^{\mathsf T}Hy\)。在 \(V_2\) 一侧逐方作正号傅里叶变换，特征正交性使输出支撑恰为
\[
\{(x,-H^{\mathsf T}x):x\in R^{|V_1|}\},
\]
且各振幅相等。没有孤立顶点时，该码各单方坐标投影满射，也没有非零单方支撑码字，故各单方约化满秩。此时存在满足目标条件的精确局部酉转换。

---

## 12.2 冗余局部空间及有效字母群

对于一般子群码 \(C\le\prod_iB_i\)，令
\[
H_i=\pi_iC,\qquad
K_i=\{a:(0,\ldots,a,\ldots,0)\in C\}.
\]
其有效字母群为
\[
B_i^{\mathrm{eff}}=H_i/K_i.
\]

令 \(C^{\mathrm{eff}}\) 是 \(C\) 在这些商群乘积中的像。定义局部等距嵌入
\[
V_i|a+K_i\rangle
=\frac1{\sqrt{|K_i|}}\sum_{b\in a+K_i}|b\rangle.
\]
因为商映射在 \(C\) 上的核为 \(\prod_i K_i\)，逐项检查归一化得到
\[
T_C=(\bigotimes_iV_i)T_{C^{\mathrm{eff}}}.
\tag{144}
\]
压缩后的码在每个商群上的投影满射，且没有非零的单方支撑码字：若某个像码字仅支撑于 \(i\)，其原像在其他各方的分量均属于相应 \(K_j\)，逐个减去这些单方码字后，剩下的第 \(i\) 方分量也属于 \(K_i\)。由 (7)、(5)，压缩后的码各单方约化最大混合。再由 (144) 得
\[
|B_i^{\mathrm{eff}}|
=\frac{|H_i|}{|K_i|}
=\operatorname{rank}\rho_i^{T_C}.
\]

因此，如果目标只是外部空间有冗余，但每方有效维数仍为 \(D=N^m\)，则 (111) 的上界对映入这些外部空间的逐方矩形滤波仍成立：对输出先作用 \(\bigotimes_iV_i^*\)，与压缩目标的重叠等于原重叠，范数不增加。若压缩结果为零，则原重叠为零；否则重新归一化只会提高平方保真度，而复合后的滤波已是同维滤波。

这里不需要、也不能假设 \(K_i\) 是 \(H_i\) 的直和因子。

---

## 12.3 不同有效维数下的局部等距分离

还有一个与滤波命题不同的加强。

**命题 12。** 令源为 \(\Gamma_N^{\otimes m}\)，其中 \(N\ge2\) 为偶数、\(m\ge1\) 为整数，局部维数 \(D=N^m\)。令目标为任意五方有限阿贝尔子群码态，允许任意有效局部维数。双方分别逐方作任意等距嵌入到同一组局部空间后，平方保真度至多为 \(99/100\)。

**证明。**

先使用 (144) 压缩目标，并将其中的等距嵌入与目标侧给定的等距嵌入复合。记压缩目标的各局部维数为 \(d_i\)，稳定子标号群为 \(M'\)。记源、压缩目标到共同局部空间 \(\mathcal H_i\) 的等距嵌入分别为 \(U_i,U_i'\)，嵌入后的单位向量分别为 \(\xi,\eta\)。假设 \(F=F(\xi,\eta)>99/100\)。

单方切割上的平坦施密特谱给出
\[
F\le\frac{d_i}{D}\le F^{-1}.
\tag{145}
\]
这里左侧与右侧分别来自两个方向的支撑秩比较。

两方切割上，目标的秩为
\[
\frac{d_id_j}{|M'[\{i,j\}]|}.
\]
与源的秩 \(D^2\) 比较，得到
\[
|M'[\{i,j\}]|\le F^{-3}<2.
\]
故压缩目标在其有效空间中也是 2-uniform。对每个连续三元组 \(J\)，\(M'[J]\) 到其中任一单方标号群的投影均单射。

将两侧局部 Weyl 算符在各自像空间的正交补上延拓为零。对 \(u\in M[J]\)、\(v\in M'[J]\)，写
\[
A_i(u)=U_iW_i(\pi_i u)U_i^*,\qquad
B_i(v)=U_i'W_i'(\pi_i v){U_i'}^*
\quad(i\in J).
\]
这些算符的 Frobenius 范数分别为 \(\sqrt D,\sqrt{d_i}\)。定义
\[
c_i(u,v)=\frac{|\operatorname{tr}(A_i(u)^*B_i(v))|}{\sqrt{Dd_i}},
\qquad L_J(u)=\sum_{v\in M'[J]}\prod_{i\in J}c_i(u,v).
\]
由目标槽算符的正交性及投影单射性，(81) 仍成立。

在 \(J\) 上取带源稳定子相位的 \(\bigotimes_{i\in J}A_i(u)\)，在 \(J^c\) 上取共同空间的恒等算符，所得算符记为 \(S_\xi(u)\)。它虽未必是整个共同空间上的酉算符，但它和它的伴随均固定 \(\xi\)，且算子范数至多为一。因此沿 \(\xi\) 及其正交补分解 \(\eta\)，仍有
\[
2F-1\le|\langle\eta,S_\xi(u)\eta\rangle|
\le\sqrt{\frac{D^3}{\prod_{i\in J}d_i}}\,L_J(u).
\]
最后一步是将压缩目标的 (4) 式嵌入共同空间并按 (83) 展开；约化的分母为 \(\prod_{i\in J}d_i\)，各槽迹的归一化因子为 \(\sqrt{Dd_i}\)。故
\[
L_J(u)\ge(2F-1)\sqrt{\frac{\prod_{i\in J}d_i}{D^3}}
\ge(2F-1)F^{3/2}.
\]
这个数大于 \(3/4\)，所以第 7.3 节的共同最大项论证仍给出 \(\lambda_J(u)\in M'[J]\)，且每槽均有 \(c_i(u,\lambda_J(u))\ge L_J(u)\)。

对 \(v=\lambda_J(u)\)，有
\[
\min_{|\lambda|=1}
\frac{\|A_i(u)-\lambda B_i(v)\|_F^2}{D}
=1+\frac{d_i}{D}-2\sqrt{\frac{d_i}{D}}\,c_i(u,v).
\]
由 (145) 和上一行下界，在归一化距离 \(\|\cdot\|_F/\sqrt D\) 下，每个源槽算符在调整相位后，到所选目标算符的距离至多为
\[
\rho=\sqrt{1+F^{-1}-2(2F-1)F^2}<\frac3{10}.
\tag{146}
\]

不同目标标号的射影距离为
\[
\sqrt{2d_i/D}\ge\sqrt{2F}.
\]
同一侧的零延拓算符仍满足模相位的 Weyl 乘法关系，因为等距嵌入满足 \(U_i^*U_i=I\)、\({U_i'}^*U_i'=I\)。这些部分等距算符的算子范数至多为一，乘积误差可以逐因子望远镜估计。因此对于 \(x,y\in M[J]\)，目标标号 \(\lambda_J(x)+\lambda_J(y)\) 与 \(\lambda_J(x+y)\) 所给出的每槽算符在调相后的距离至多为 \(3\rho\)。因为
\[
3\rho<\sqrt{2F},
\]
两者必为同一标号，故每个 \(\lambda_J\) 都是群同态。

还要比较不同生成支撑上的交换因子。取 \(i\in J\cap K\)、\(x\in M[J]\)、\(y\in M[K]\)，允许 \(J=K\)。记
\[
\gamma=\Omega_i(\pi_i x,\pi_i y),\qquad
\gamma'=\Omega_i'(\pi_i\lambda_J(x),\pi_i\lambda_K(y)).
\]
比较两个槽算符及其伴随组成的四因子交换子时，各次调相的标量相消，故在**不再调相**的归一化距离下，误差至多为 \(4\rho\)。两个交换子分别是 \(\gamma\Pi_i,\gamma'\Pi_i'\)，其中 \(\Pi_i=U_iU_i^*\)、\(\Pi_i'=U_i'{U_i'}^*\)。由于
\[
\frac{\|\gamma\Pi_i-\gamma'\Pi_i'\|_F^2}{D}
=1+\frac{d_i}{D}
-\frac{2\operatorname{tr}(\Pi_i\Pi_i')}{D}
 \operatorname{Re}(\overline\gamma\gamma'),
\qquad
\operatorname{tr}(\Pi_i\Pi_i')=\|U_i^*U_i'\|_F^2\ge0,
\]
若相位商实部非正，则距离平方至少为
\[
1+d_i/D\ge1+F,
\]
与 \(4\rho<\sqrt{1+F}\) 矛盾。

若交换因子不完全相同，选定一个发生错误的 \(x\)，由同态性，\(y\mapsto\overline\gamma\gamma'\) 是 \(M[K]\) 上的非平凡特征。其平均值为零，必有一个取值实部非正。因此交换因子完全相同，即 (96) 对所有这些生成支撑成立。

重复第 7.6 节的关系子群构造，第一投影满射、第二投影单射。由满射的核阶数公式及子群阶数整除性，\(D^2\mid|\mathcal R_i|\) 且 \(|\mathcal R_i|\mid d_i^2\)，得到
\[
D^2\mid d_i^2.
\]
由 (145)，
\[
1\le\frac{d_i^2}{D^2}\le F^{-2}<2.
\]
这是正整数，只能为一。故所有 \(d_i=D\)。

此时关系子群的两个投影均为同构。由 (96) 和生成条件，得到将 \(M\) 送入 \(M'\) 的逐方保交换因子同构；两稳定子标号群的阶数均为 \(D^5\)，故像恰为 \(M'\)。这违反第 8 节的奇偶性障碍，无须假设两侧嵌入后的局部像空间重合。证毕。

这个结论针对的是局部**等距嵌入**。

对于任意矩形滤波，如果允许目标有效维数任意降低，则前述乘积态反例表明不能作同样断言。

---

## 12.4 矩形滤波的一个正向扩展

仍取命题 12 的源态和目标类。现允许从各源空间到相应目标外部空间的任意逐方矩形线性映射，要求总输出非零。如果所有目标有效局部维数均满足 \(d_i\ge D\)，则归一化输出与目标的平方保真度仍至多为 \(1-c\)，例如可以取
\[
c=\frac1{1600}.
\]

证明如下。

反设某个矩形滤波输出归一化后与目标的平方保真度大于 \(1-1/1600\)。按第 12.2 节压缩目标并相应地复合滤波，压缩输出非零，且平方保真度不减。记压缩后的归一化输出和目标分别为 \(\varphi,\eta\)，源为 \(\psi\)。令 \(F=F(\varphi,\eta)\)，由 (1) 及 \(2(1-F)/(1+\sqrt F)\le(1-F)/F\) 得
\[
\partial(\varphi,\eta)<1/\sqrt{1599}.
\]

矩形极分解中的部分等距映射现在可以补成从 \(\mathbb C^D\) 到 \(\mathbb C^{d_i}\) 的等距嵌入，记为 \(U_i\)。

在滤波正部本征基的像及其正交补组成的基中测量。若出现补空间字母，则在该方将它独立随机重标为 \(D\) 个源字母中的均匀一个。输出 \(\varphi\) 支撑于各 \(U_i\) 的像的张量积，故其测量分布 \(q\) 不受此操作影响，仍是源测量分布 \(p\) 的 (35) 式倾斜。压缩目标是 1-uniform，故其测量分布经过重标后所得 \(r\) 的每个单方字母概率为
\[
\frac1{d_i}+\frac{d_i-D}{Dd_i}=\frac1D.
\]
因此 \(r_i=p_i\)。

由 (73) 的反三角不等式论证及第 5 节的随机核收缩性，\(h(q,r)\le\partial(\varphi,\eta)<1/\sqrt{1599}<18/175\)。再用 (71) 的同相系数论证及定理 5 的 (37)，得到
\[
\|\varphi-(\bigotimes_iU_i)\psi\|_2
\le\sqrt{25/3}\,\partial(\varphi,\eta).
\]
从而
\[
\partial((\bigotimes_iU_i)\psi,\eta)
<
\frac{1+5/\sqrt3}{\sqrt{1599}}<\frac1{10}.
\]
由 (1)，局部等距嵌入后的平方保真度大于 \(99/100\)，与命题 12 矛盾。

---

## 12.5 2-uniform 假设不能简单降为 1-uniform

下面给出一个固定局部维数的反例。

取四量子比特态
\[
\psi_s=
\sqrt{\frac{1-s}{2}}(|0000\rangle+|1111\rangle)
+\sqrt{\frac{s}{2}}(|0011\rangle+|1100\rangle),
\]
其中 \(0<s<1/4\)。

它是 1-uniform，但不是 2-uniform。

只对第一和第三方作正对角滤波，在词
\[
|a,a,b,b\rangle
\]
上将振幅乘以
\[
2^{(b-a)/2}.
\]
这是逐方乘积权重。输出归一化因子的平方为
\[
1+\frac s4.
\]
记归一化输出为 \(\varphi_s\)。因任意两个不同支撑词至少在两位上不同，源和输出的单方约化均对角。输出中第一、二方取一的概率为 \(1/2-3s/(8(1+s/4))\)，第三、四方为 \(1/2+3s/(8(1+s/4))\)。故各单方与 \(I/2\) 的 Hellinger 偏差均为 \(O(s)\)。

但是，在 \(\{1,3\}\mid\{2,4\}\) 切割上，源和输出的系数矩阵都是施密特配对形式。

源到矩阵秩至多二的集合的距离为
\[
\sqrt{s},
\]
输出到该集合的距离为
\[
\sqrt{\frac{5s/4}{1+s/4}}.
\]
这两个量分别是两个最小施密特系数的平方和开方。这里比较的秩至多二的矩阵无须归一化。事实上，对任意这样的近似矩阵，投影到其列空间至多保留原矩阵两个最大奇异值的平方和：在左奇异向量基中，投影的对角元介于零和一之间，总和至多为二。截留两个最大奇异值恰能达到该界。由于 \(s<1/4\)，输出中两个较小的未归一化系数平方确为 \(s\) 和 \(s/4\)。

到一个固定集合的距离函数是 1-Lipschitz，且矩阵秩至多二的集合在切割两侧的酉变换下不变。因此
\[
d_{\mathrm{LU}}(\varphi_s,\psi_s)
\ge
\left(\sqrt{\frac54}-1+o(1)\right)\sqrt{s}.
\]
这不可能被 \(O(s)\) 的单方 Hellinger 偏差线性控制。

所以定理 6 的两方独立性条件具有实质作用。这个反例在固定方数和固定局部维数下令源态随 \(s\) 变化，排除的是对所有 1-uniform 源态统一的单方偏差线性界。

---

# 13. 退化情形与独立核对

## 13.1 奇数模数

偶数模数条件并非证明技术造成的。

若 \(N\ge3\) 为奇数，则 \(2\) 在 \(R\) 中可逆。对每方作变量替换
\[
r=x+\frac12y,\qquad s=x-\frac12y.
\]
可得
\[
Q(r)-Q(s)=\sum_i(x_i y_{i+1}+y_i x_{i+1}).
\]
该替换的逆为 \(x=(r+s)/2,\ y=r-s\)。右侧指数正是 \(\mathcal G(J)\) 的指数，而 (113) 的傅里叶变换对任意 \(N\ge2\) 均成立，故
\[
X\otimes\overline X\simeq_{\mathrm{LU}}Y.
\]
结合四份共轭反转 (20)，有
\[
X^8\simeq_{\mathrm{LU}}Y^4.
\]
再取任意正整数次幂即得 \(X^{8t}\simeq_{\mathrm{LU}}Y^{4t}\)。因此奇数 \(N\ge3\) 时，在匹配份数上甚至存在无催化精确局部酉等价，一致间隙不成立。

这与 (105) 的奇偶性障碍完全吻合。

## 13.2 小模数与空幂

- \(N=2\) 时，所有环上线性比较仍然合法；(105) 直接成为 \(0=1\)。
- \(N=1\) 时所有张量都是乘积态，不存在非零间隙。主命题限定正偶数，已排除该情形。
- \(m=0\) 或 \(t=0\) 时双方均为张量单位，间隙不成立，因此正整数条件不可省略。
- 输出为零时，归一化保真度没有定义，始终排除。
- 对量子刚性定理，若 \(k=2,3\)，非平凡纯态不可能所有两方约化均最大混合。三方情形由纯态互补秩相等得到 \(d_id_j=d_\ell\) 的三组等式，迫使所有维数为一。单方情形的局部酉轨道本身包含全部单位向量，距离结论平凡。

## 13.3 可独立复现的有限判据

本稿中以下检查完全可以在有限群或整数矩阵上独立完成：

1. 用 (102) 枚举小 \(N,m\) 的逐方保图自同态，验证其必为 (103)。
2. 对偶数 \(N\)，检查 (104) 的对角元矛盾。
3. 在整数上直接验证第 10.2 节三个三着色矩阵恒等式。
4. 用 (130) 验证稀有支撑面的矩不变性。
5. 对第 11.3 节的七类词分别累加任意单点和任意两点的出现概率。
6. 对任意固定 \(k\) 和足够大的素数 \(Q\)，通过四点评价的 Vandermonde 行列式验证标签可恢复性。

例如，以下有限计数可以直接复算：

- 对 \(m=1\)、\(N=2,\ldots,8\)，(12) 共给出 \(\sum_{N=2}^8N^5=61775\) 个图标号。固定一个连续三元组并令其余平移标号为零，共有 \(\sum_{N=2}^8N^3=1295\) 个候选三元组；外部两条相位方程恰使两端平移为零。对 \(N=2,4,6,8\)，(105) 的单个对角元共有 \(2+4+6+8=20\) 个候选剩余类，均不能满足等式。
- 在 (131) 中取 \(n=4\)，八个不同数量对构成正质量支撑，低面质量为 \(1/1024\)，第一块的条件单方概率为 \(1/6\)，(134) 的修复质量为 \(1/5\)。
- 单独核对标签机制时，取 \(k=8\)、\(Q=11\) 及两个不同消息标号，一个在 \(\mathcal L\) 内、一个在外。允许的完整标签词共 \(11^2+11^3=1452\) 个，四点评价子集有 \(\binom84=70\) 个，按消息分别核对两点评价均匀性有 \(2\binom82=56\) 项。这里仅核对条件标签机制，不把两个消息本身当作一般两两独立源。
- 开关例的七行词数依次为 \(n,9\binom n2,3n^2,3n,1,n,1\)。将每行的单词质量乘以相应词数即可复算归一化因子。单标记无开关词的平方根交叉项还给出 \(H_0^2/u=n+4-2n\sqrt u+O_n(u)\)，可与 (140) 的首项相互核对。

另有 \(400\) 组倾斜样例及 \(1026\) 项常数检查的汇总计数，但缺少对应的逐项输入和完整验算式，不能据此独立复原全部数值或推断最坏情形。上述有限核对均不替代一般证明。

---

# 14. 文献依赖与结论边界

## 14.1 本文使用的论文层结果

本文作为黑箱使用的论文结果限于：

- 《Euclidean geometry in the asymptotic spectrum of tensors》（2026 年 11 月 24 日版），定理 1.1、5.3：欧氏谱系统的存在及共享标签的平均宽度归一化。
- 《Arithmetic tensor geometry》（2026 年 12 月 11 日版），阿贝尔码高斯切割公式附录中的同名定理：有限阿贝尔子群码的逐系统高斯切割公式。

Bermejo-Vega 与 Van den Nest（arXiv:1210.3637）的有限阿贝尔群稳定子正规形与第 3.1 节一致，本文已单独证明所需部分。关于子系统稳定子码的 CSS 加倍，可对照 arXiv:2311.18003；(18) 还明确指定了共轭配对、逐方酉变换、输出标号码及归还的催化剂。

关于稳定子态的局部酉与局部 Clifford 等价，可对照 Van den Nest 等（arXiv:quant-ph/0411115）。二元稳定子标号的局部投影判别及利用极小支撑寻找 CSS 代表的相关问题，分别见 arXiv:2610.28737v1 和 arXiv:2612.11944。本文第 7、8 节直接处理按方分组后任意有限阿贝尔字母群之间的保交换因子同构，并给出从高重叠到精确同构的定量证明。

关于局部滤波正规形和张量缩放，可对照 Verstraete 等（arXiv:quant-ph/0105090v5）、Bürgisser 等（arXiv:1711.08039v1、arXiv:1804.04739）。关于正则最优传输及 Schrödinger 桥的稳定性问题，可对照 Eckstein 与 Nutz（arXiv:2110.06798v3）、Duan 等（arXiv:2604.23461v1）及 Yao 等（arXiv:2604.15191v1）。第 5 节的设定是固定两两独立的参考联合分布，允许结构零，并使用逐边缘 Hellinger 偏差或具有指定边缘的参考分布距离；第 6 节比较的是输出与固定源态的局部酉轨道。

这些相关工作仅用于说明问题背景，不从摘要推断本文的定量结论。特别地，本文没有使用《Arithmetic tensor geometry》的共享标签相关性定理去处理一般子群码目标，也没有将其模谱假设转移到本题。

## 14.2 主要证明增量

以下各部分的数学结论及其证明作用相互区分：

1. 有限阿贝尔稳定子态的三份变量替换和四份共轭反转，进而得到可复用的一份态催化恒等式。
2. 利用中心化截断、低尾符号和归一化约束证明维数无关的双重 Hellinger 刚性估计。
3. 通过极小支撑上的共同 Pauli 标号、角距离差分及特征平均，将高局部酉重叠精确化为保交换因子的群同构。
4. 从逐方投影判据得到偶模数五环的代数矛盾。
5. 用整数交叉矩阵和五环三着色给出全部整数份数的精确限制判据。
6. 通过稀有支撑面、开关构造和多项式标签，证明量子局部酉优化之后关于方数的全局与局部最优幂次。

这些结论不是从有限检查、精确不等价或普通谱相等单独推得的。上述文献对照不构成文献优先性判断。

---

# 15. 最终结论

对每个正偶数 \(N\)、每个正整数 \(t\)、每个普通复五方张量谱点 \(\Phi\)，以及每个整个欧氏平坦上的普通兼容谱价系统 \(H\) 和其中任意五个位置 \(x_0,\ldots,x_4\)，同时成立
\[
\boxed{
\begin{gathered}
\forall\Phi,\qquad
\Phi(\Gamma_N^{\otimes8})
=\Phi(T_{L_N}^{\otimes4}),\\[1mm]
H(\Gamma_N^{\otimes8t};x)
=H(T_{L_N}^{\otimes4t};x)
=8t\log_2N\,
W\bigl(\{x_i+x_j:i<j\}\bigr),\\[1mm]
\Gamma_N^{\otimes(8t+1)}
\simeq_{\mathrm{LU}}
\Gamma_N\otimes T_{L_N}^{\otimes4t},\\[1mm]
\sup_{\text{非零逐方线性滤波输出 }\varphi
\text{，源为 }\Gamma_N^{\otimes8t}}
|\langle\varphi,T_{L_N}^{\otimes4t}\rangle|^2
\le\frac{99}{100}.
\end{gathered}}
\]

最后一行的 \(\varphi\) 遍及五个局部方阵作用所产生的非零输出的归一化向量，每方局部维数为 \(N^{8t}\)。该行的目标可以替换为任意同维、各单方约化满秩的有限阿贝尔子群码态；这一推广不包括前三行的谱值及催化等价结论。

因此，对五环相位态与其稳定子标号码态，结论可以概括为：

**全普通谱相等、逐系统欧氏切割价格相等；对固定 \(N\)，一份与 \(t\) 无关的 \(\Gamma_N\) 催化剂足以实现精确双向局部酉转换，但在没有催化剂、没有额外拷贝的匹配资源量上，即使允许奇异滤波和任意小的非零成功概率，仍有与 \(N,t\) 无关的一致平方保真度损失。**