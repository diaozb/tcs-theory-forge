# 双控制点隐排列的精确绕行公式
## 受控矩阵容量、共同预算谱扩张与谱线段的唯一性

### 摘要

**本题的结论是肯定的。** 对任意域、任意普通归一化张量谱点、任意两个正距离的控制站点、任意两个数据端点和任意固定整数 \(D\ge 2\)，都有
\[
\boxed{\displaystyle
\lim_{n\to\infty}
\frac{J(T_n)-d(a,b)\ln(n!)}{n\ln D}
=
\min_{z\in[a,b]}\bigl(d(K,z)+d(z,V)\bigr).
}
\]

不需要两个端点具有相同投影，也不需要给定配置包含等距平坦梯形。

证明的核心是以下两个相互独立的等式。

1. 隐排列的归一化价格等于任意**受控矩阵族**的容量。这里的矩阵不要求秩一，因而能够检测两个端点的联合代价。
2. 受控矩阵容量等于在同尺度谱扩张中，经过**同一个自由点**的两根线的最小合计价格。

对于两个控制站点，本文进一步直接从谱点公理证明自由点的线段刻画以及线段中间点的谱价格唯一性。为此使用一个三阶张量退化和一个外代数望远镜恒等式，从而不必把新谱扩张预先视为原谱空间的子空间。

正文还给出两个推论：有限多根线共用同一隐排列时的联合价格公式，以及固定字母表下收敛关于域和归一化谱点的一致性。

---

## 1. 问题、记号与主要结果

### 1.1. 张量谱点

设 \(\mathbb k\) 为任意域，不限制其特征和基数。设 \(B\) 为有限站点集，\(|B|\ge 2\)。

张量在每个站点有一个有限维向量空间。同一站点的多个形式槽合并为一个张量因子；未使用的站点补一维因子。

记 \(U\preceq T\) 表示存在各站点的局部线性映射，其张量积将 \(T\) 映到 \(U\)。张量积按站点合并，记为 \(TU\) 或 \(T\otimes U\)。全直和 \(\oplus_B\) 要求在 \(B\) 的每个站点都使用分离的坐标块。

固定普通归一化谱点
\[
F:\{\mathbb k\text{ 上的 }B\text{-张量}\}\longrightarrow\mathbb R_{\ge0},
\]
满足
\[
\begin{gathered}
F(0)=0,\qquad F(\mathbf1)=1,\\
U\preceq T\implies F(U)\le F(T),\\
F(TU)=F(T)F(U),\\
F(T\oplus_B U)=F(T)+F(U).
\end{gathered}
\]

全文使用自然对数，置
\[
J(T)=\ln F(T),\qquad J(0)=-\infty.
\]

对非空 \(A\subseteq B\)，定义
\[
\Delta_A(q)=\sum_{i=0}^{q-1}e_i^{\otimes A},
\qquad
J(\Delta_A(q))=W(A)\ln q.
\]
记 \(E_{xy}(q)\) 为分别位于 \(x,y\) 的两个形式槽之间的 \(q\) 元线，令
\[
d(x,y)=W(\{x,y\}).
\]
当 \(x=y\) 时，仍保留两个形式槽，此时线是一个非零局部向量，价格为零。

### 1.2. 隐排列

暂时允许 \(S\subseteq B\) 为任意非空控制集，记
\[
L=W(S).
\]

对正整数 \(D,n\)，定义
\[
T_n(D)=
\sum_{\pi\in\mathfrak S_n}\sum_{w\in[D]^n}
e_\pi^{\otimes S}\otimes e_w^{(K)}
\otimes e_{\pi w}^{(V)},
\]
其中
\[
(\pi w)_{\pi(j)}=w_j.
\]
不同角色占据同一站点时，仍保留各自的形式槽。

记
\[
f_n(D)=J(T_n(D))-L\ln(n!).
\]

### 1.3. 受控矩阵容量

给定整数 \(m\ge1,r\ge2\) 和矩阵族
\[
\mathbf A=(A_0,\ldots,A_{m-1}),\qquad
A_i\in\mathbb k^{r\times r},
\]
定义
\[
\mathsf X(\mathbf A)
=
\sum_{i=0}^{m-1}e_i^{\otimes S}\otimes A_i^{(K,V)},
\]
其中
\[
A_i^{(K,V)}
=\sum_{x,y=1}^r(A_i)_{xy}e_x^{(K)}\otimes e_y^{(V)}.
\]

定义受控矩阵容量
\[
\boxed{
\mathcal C_F(S;K,V)=
\sup_{\substack{m\ge1,\ r\ge2,\ \mathbf A\\
\mathsf X(\mathbf A)\ne0}}
\frac{J(\mathsf X(\mathbf A))-L\ln m}{\ln r}.
}
\tag{1}
\]

下文在没有歧义时简记为 \(\mathcal C\)。

设 \(o\notin B\) 是形式新增站点。称 \(B\cup\{o\}\) 上的普通归一化谱点 \(\widehat F\) 是 \(F\) 的**同尺度扩张**，如果对每个旧张量 \(Y\)，在 \(o\) 补一维因子所得的 \(\overline Y\) 满足
\[
\widehat F(\overline Y)=F(Y).
\]

记
\[
\mathscr E_F(S)=
\left\{\widehat F:
\begin{array}{l}
\widehat F\text{ 是 }F\text{ 的同尺度扩张},\\
\widehat W(S\cup\{o\})=L
\end{array}\right\}.
\]

### 定理 1（联合受控矩阵变分式）

在以上假设下，对每个固定整数 \(D\ge2\)，
\[
\boxed{
\lim_{n\to\infty}\frac{f_n(D)}{n\ln D}
=
\mathcal C_F(S;K,V)
=
\min_{\widehat F\in\mathscr E_F(S)}
\bigl(\widehat d(K,o)+\widehat d(o,V)\bigr).
}
\tag{2}
\]

特别地，右端的最小值达到，左端的极限存在，且归一化结果与 \(D\) 无关。

### 定理 2（双控制点绕行公式）

设
\[
S=\{a,b\},\qquad L=d(a,b)>0,
\]
并令 \(X\) 为题设的任意完备测地谱实现，\(I=[a,b]\)。

则
\[
\boxed{
\lim_{n\to\infty}
\frac{J(T_n(D))-W(S)\ln(n!)}{n\ln D}
=
\min_{z\in I}\bigl(d(K,z)+d(z,V)\bigr).
}
\tag{3}
\]

这里的谱实现只需具有以下题设性质：

- 旧站点上的张量价格保持；
- 每个有限正直径配置上的价格是某个普通谱点对数的正倍数，并且不同有限支撑上的价格相容；
- 线价格给出空间距离；
- 存在从 \(a\) 到 \(b\) 的测地线。

以下证明不需要调用整个谱空间的 \(\mathrm{CAT}(0)\) 定理。所需的线段性质将在第 5 节直接证明。

---

## 2. 基本价格运算与分块估计

### 2.1. 初等价格规则

每个非零张量 \(Y\) 都可以通过局部线性泛函限制到 \(\mathbf1\)。另一方面，把 \(Y\) 展开为有限个简单张量之和，可知存在整数 \(b_Y\ge1\) 使
\[
\mathbf1\preceq Y\preceq\Delta_B(b_Y).
\]
因此
\[
1\le F(Y)\le b_Y.
\]

函数 \(q\mapsto F(\Delta_A(q))\) 非减且乘法。对 \(q\ge2\)，比较 \(q^k\) 与相邻的两个二次幂，再令 \(k\to\infty\)，得到
\[
F(\Delta_A(q))=q^{W(A)},\qquad
W(A)=\frac{\ln F(\Delta_A(2))}{\ln2}.
\]
特别地，
\[
W(B)=1,\qquad W(\{x\})=0,\qquad 0\le W(A)\le1.
\]

删除共同标签的部分副本是局部限制，故 \(W\) 关于集合包含单调。

线的复合给出三角不等式。更一般地，移动一个维数为 \(r\) 的槽，从 \(x\) 到 \(y\)，可以通过提供 \(E_{xy}(r)\) 并在 \(x\) 收缩实现。反向移动同理，故对非零张量有
\[
|J(T_{\mathrm{new}})-J(T_{\mathrm{old}})|
\le d(x,y)\ln r.
\tag{4}
\]
因此，距离为零的站点可以在价格计算中合并或拆开。

若某个站点已有一个标准基标签，则在该站点重复附加这个标签的副本不改变价格：复制由 \(e_i\mapsto e_i\otimes e_i\) 实现，删除副本由 \(e_i\mapsto1\) 实现。

最后，同格式张量的普通和是其全直和的限制，所以
\[
F\left(\sum_{\nu=1}^hY_\nu\right)
\le\sum_{\nu=1}^hF(Y_\nu).
\tag{5}
\]
相应地，
\[
J\left(\sum_{\nu=1}^hY_\nu\right)
\le\max_\nu J(Y_\nu)+\ln h.
\tag{6}
\]

这里的普通和与全直和始终加以区别。

### 2.2. 任意域上的形式参数引理

后面会使用插值和整数权重退化。为避免有限域及正特征中的隐含假设，先证明所需的价格比较。

**引理 3（形式参数比较）。** 设 \(U,Y\) 是定义在 \(\mathbb k\) 上的 \(B\)-张量。假设存在局部矩阵
\[
M_x(t,\varepsilon)\in
\operatorname{Mat}\bigl(\mathbb k(t)[\varepsilon,\varepsilon^{-1}]\bigr),
\qquad x\in B,
\]
满足
\[
Z(t,\varepsilon)=
\left(\bigotimes_{x\in B}M_x(t,\varepsilon)\right)U
\]
的全部坐标属于 \(\mathbb k(t)[\varepsilon]\)，并且
\[
Z(t,0)=Y.
\]
则
\[
F(Y)\le F(U).
\]

**证明。**

分别清除每个局部矩阵关于 \(t\) 的分母，设全部清分母因子的乘积为非零多项式 \(p(t)\)。清分母后产生的张量是 \(p(t)Z(t,\varepsilon)\)。

设 \(p(t)\) 的最低非零次项为 \(ct^e\)，其中 \(c\in\mathbb k^\times\)。对每个正整数 \(k\)，有
\[
[t^{ek}\varepsilon^0]\,
\bigl(p(t)Z(t,\varepsilon)\bigr)^{\otimes k}
=c^kY^{\otimes k}.
\tag{7}
\]

在每个站点，将清分母后的局部矩阵的 \(k\) 次张量幂按 \(t,\varepsilon\) 的次数展开。两个指数的取值范围分别具有 \(O(k)\) 个整数值；其中 \(\varepsilon\) 的局部指数允许为负。

因此，式 (7) 左端可以写成至多
\[
O\bigl((k+1)^{2|B|}\bigr)
\]
个 \(U^{\otimes k}\) 的局部限制之和。隐含常数只依赖固定的局部矩阵及站点集。每个系数矩阵均定义在原域 \(\mathbb k\) 上。

非零纯量不改变谱点值。由 (5)，
\[
F(Y)^k
\le O\bigl((k+1)^{2|B|}\bigr)F(U)^k.
\]
取 \(k\) 次方根并令 \(k\to\infty\)，即得结论。∎

这个引理并未假定原谱点已经扩张到 \(\mathbb k(t)\)。有理函数只用于构造局部矩阵，最终的系数提取回到原域。

### 2.3. 公共标签复制

下面的结论对应所附 Family 379《Euclidean geometry in the asymptotic spectrum of tensors》的 Proposition `lem:submod`。这里给出完整的形式参数证明。

**引理 4（公共标签复制）。** 设 \(C\subseteq B\) 非空，张量 \(Y\) 在 \(C\) 中每个站点已有共同的 \(q\) 元标准基标签。向 \(z\notin C\) 再添加这个标签的一份副本得到 \(Y'\)。则
\[
\boxed{
J(Y')\le J(Y)+
\bigl(W(C\cup\{z\})-W(C)\bigr)\ln q.
}
\tag{8}
\]

**证明。**

零张量以及 \(q=1\) 的情形直接成立。若 \(|C|=1\)，从唯一的标签站点向 \(z\) 提供一根 \(q\) 元线即可。

设 \(C=\{1,\ldots,p\}\)，其中 \(p\ge2\)，共同标签为 \(h\in\{0,\ldots,q-1\}\)。

从
\[
Y\Delta_{C\cup\{z\}}(Q),
\qquad Q=2p(q-1)+1
\]
出发，在 \(C\) 中各站点添加新标签 \(v_1,\ldots,v_p\)，在 \(z\) 添加标签 \(g\)，均取值于 \(\{0,\ldots,q-1\}\)。

先施加整数等式
\[
g=h+\sum_{j=2}^pv_j-(p-1)v_1.
\tag{9}
\]
为此，对插值变量使用如下局部指数：
\[
q-1-h+(p-1)v_1,\qquad
q-1-v_j\quad(2\le j\le p),\qquad
g.
\]
总次数不超过 \(2p(q-1)\)，提取次数 \(p(q-1)\) 的系数恰好给出 (9) 的指示函数。

在 \(\mathbb k(t)\) 中选择 \(Q\) 个互异插值节点。利用所提供的 \(Q\) 元共同标签选择相同的插值节点，并将插值系数放在站点 \(1\)，便实现上述系数提取。结果定义在 \(\mathbb k\) 上，故可应用引理 3。

在式 (9) 的支撑上，
\[
(g-h)^2
=g^2-h^2-2h\sum_{j=2}^pv_j+2(p-1)hv_1
\]
是局部整数权重之和，因为每个控制站点均知道 \(h\)。

以这些权重作为形式参数的指数，取常数项，恰保留 \(g=h\)。此时
\[
\sum_{j=2}^pv_j=(p-1)v_1.
\]
再使用局部权重之和
\[
\sum_{j=2}^pv_j^2-(p-1)v_1^2
=\sum_{j=2}^p(v_j-v_1)^2,
\]
取常数项后恰保留所有 \(v_j\) 相等的项。

该共同值与 \(h\) 独立，所以最终张量正是
\[
Y'\Delta_C(q).
\]
两次退化均符合引理 3。于是
\[
J(Y')+W(C)\ln q
\le J(Y)+W(C\cup\{z\})\ln Q.
\]

将这一构造用于 \(Y^{\otimes k}\)，将原标签合并为一个 \(q^k\) 元标签，除以 \(k\) 并利用
\[
\lim_{k\to\infty}
\frac{\ln(2p(q^k-1)+1)}{k}
=\ln q,
\]
得到 (8)。∎

这里的平方均是整数指数的平方，不是在基域上使用正定二次型。

### 2.4. 分块下界

**推论 5（分块下界）。** 设
\[
Y=\sum_{\eta=1}^h e_\eta^{\otimes C}\otimes Y_\eta,
\qquad \varnothing\ne C\subseteq B,
\]
其中各 \(Y_\eta\ne0\)。则
\[
\boxed{
J(Y)\ge W(C)\ln h+\min_\eta J(Y_\eta).
}
\tag{10}
\]

**证明。**

将标签 \(\eta\) 逐站点复制到全部 \(B\)。由引理 4 的望远镜求和，价格增加至多
\[
(1-W(C))\ln h.
\]

复制后的张量是各 \(Y_\eta\) 的全直和，价格为
\[
\ln\sum_{\eta=1}^h\exp J(Y_\eta)
\ge\ln h+\min_\eta J(Y_\eta).
\]
两式相减得到 (10)。∎

**使用规则。** 在应用 (10) 之后，可以在每个固定标签块内分别估价。各块内使用的局部映射可以依赖该块的固定标签。这并不意味着原张量中的非控制站点已经知道该标签。

### 2.5. 字母表和长度的比较

对正整数 \(q_1,q_2\)，有
\[
f_n(q_1q_2)\le f_n(q_1)+f_n(q_2).
\tag{11}
\]

事实上，在两个独立隐排列的乘积中，控制站点将排列对重标为
\[
(\pi_1,\sigma),\qquad
\sigma=\pi_2\pi_1^{-1}.
\]
固定 \(\sigma\) 后，在 \(V\) 的第二个数据槽施加固定排列 \(\sigma^{-1}\)，所得块与 \(T_n(q_1q_2)\) 局部等价。由 (10)，
\[
J(T_n(q_1))+J(T_n(q_2))
\ge L\ln(n!)+J(T_n(q_1q_2)).
\]
这就是 (11)。

限制字母表还给出
\[
q_1\le q_2\implies f_n(q_1)\le f_n(q_2).
\tag{12}
\]

固定排列标签后，词线与 \(E_{KV}(D^n)\) 局部等价。再用 (10)，得到
\[
f_n(D)\ge n\,d(K,V)\ln D.
\tag{13}
\]

另外，令 \(f_0(D)=0\)，则有
\[
f_{n+m}(D)\ge f_n(D)+f_m(D).
\tag{14}
\]
为证明这一点，按前 \(n\) 个输入位置在排列下的像集分块。该像集有 \(\binom{n+m}{n}\) 种取值，控制站点知道它。固定像集后，在 \(V\) 作一次固定重排，块内剩余两个独立排列，因而该块与 \(T_n(D)T_m(D)\) 局部等价。应用 (10) 并使用阶乘恒等式即可。

式 (11)、(14) 分别是后面字母表放大和长度比较的依据。

---

## 3. 同一隐排列可以恢复任意受控矩阵族

本节证明定理 1 的第一个等号。

### 3.1. 容量的初步上下界

对任意 \(x\in S\)，从
\[
\Delta_S(m)E_{xK}(r)E_{xV}(r)
\]
出发，在 \(x\) 利用控制标签 \(i\)，对两根线的当地端点施加系数为 \(A_i\) 的联合收缩，即得到 \(\mathsf X(\mathbf A)\)。

因此
\[
d(K,V)\le\mathcal C
\le\min_{x\in S}\bigl(d(K,x)+d(x,V)\bigr)\le2.
\tag{15}
\]
左端通过取 \(m=1\) 和 \(A_0=I_r\) 得到。

另一方面，在容量定义中取
\[
m=n!,\qquad r=D^n,
\]
矩阵族为所有词排列矩阵，则 \(\mathsf X(\mathbf A)\) 正是 \(T_n(D)\)。故
\[
\frac{f_n(D)}{n\ln D}\le\mathcal C
\qquad(n\ge1).
\tag{16}
\]

下面证明反向的渐近不等式。

### 3.2. 有限模拟引理

记
\[
s=|S|,\qquad c=s+1,
\]
以及
\[
W_K=W(S\cup\{K\}),\qquad
W_V=W(S\cup\{V\}),\qquad
\alpha=W_K+W_V-L.
\]
由宽度单调性，
\[
0\le L\le\alpha\le2-L.
\]

**引理 6（受控矩阵的有限模拟）。** 给定 (1) 中任意 \(m,r,\mathbf A\)，定义
\[
q=2m,\qquad M=q^m,\qquad P=(q-1)^m,
\qquad
R=\left\lfloor\frac{P-1}{2c}\right\rfloor+1.
\tag{17}
\]
则对每个 \(n\ge1\)，
\[
\boxed{
\frac{f_n(2r)}n
\ge
J(\mathsf X(\mathbf A))-L\ln m
-\alpha\ln(4c)
-\frac{\alpha R\ln(n+1)}n.
}
\tag{18}
\]

特别地，除最后一项外，模拟损失与矩阵数目、矩阵维数和矩阵系数均无关。

对于两个控制站点，\(c=3\)，常数项为 \(\alpha\ln12\)。

#### 证明第一步：引入两组辅助标签

令
\[
\Lambda=(\mathbb Z/q\mathbb Z)^m,\qquad |\Lambda|=M,
\]
坐标编号为 \(0,\ldots,m-1\)，记标准单位向量为 \(\epsilon_i\)。

定义群同态
\[
\rho:\Lambda\longrightarrow\mathbb Z/m\mathbb Z,
\qquad
\rho(\theta)=\sum_{i=0}^{m-1}i\theta_i\pmod m.
\]
由于 \(m\mid q\)，此式定义良好。当 \(m\ge2\) 时，\(\rho(\epsilon_1)=1\)；当 \(m=1\) 时目标群平凡。因此 \(\rho\) 总是满射。

令
\[
H=\ker\rho,\qquad |H|=M/m.
\]
由于 \(\rho(\epsilon_i)=i\bmod m\)，每个 \(\lambda\in\Lambda\) 均有唯一表示
\[
\lambda=h+\epsilon_i,
\qquad h\in H,\quad 0\le i<m.
\tag{19}
\]

取无绕回区域
\[
G=\{0,\ldots,q-2\}^m\subseteq\Lambda.
\]
它满足
\[
|G|=P,\qquad
\frac PM=\left(1-\frac1{2m}\right)^m\ge\frac12,
\tag{20}
\]
最后一个不等式来自 Bernoulli 不等式。

考虑输入张量
\[
U_n=
T_n(2r)
\Delta_{S\cup\{K\}}(M)^{\otimes n}
\Delta_{S\cup\{V\}}(M)^{\otimes n}.
\]
其价格精确为
\[
J(U_n)=J(T_n(2r))+n(W_K+W_V)\ln M.
\tag{21}
\]

分别将两组辅助标签记为
\[
\boldsymbol\xi,\boldsymbol\eta\in\Lambda^n.
\]
若某个数据端点已属于控制集，则可以在当地重复相应的标签槽，以便将控制角色和数据角色分别操作。

每个控制站点都知道
\[
(\pi,\boldsymbol\xi,\boldsymbol\eta).
\]
对每个输入通道 \(j\)，利用 (19) 唯一定义
\[
\eta_{\pi(j)}-\xi_j=h_j+\epsilon_{i_j},
\qquad
\gamma_j=\xi_j+h_j.
\tag{22}
\]

在控制站点仅保留满足全部 \(\gamma_j\in G\) 的项。

保留的标签与
\[
(\boldsymbol h,\pi,\boldsymbol i,\boldsymbol\gamma)
\in H^n\times\mathfrak S_n
\times\{0,\ldots,m-1\}^n\times G^n
\]
之间存在双射。逆映射为
\[
\xi_j=\gamma_j-h_j,\qquad
\eta_{\pi(j)}=\gamma_j+\epsilon_{i_j}.
\tag{23}
\]

对固定的 \(\boldsymbol h\) 块，\(K\) 可以对自己的辅助标签施加固定平移
\[
\boldsymbol\xi\longmapsto\boldsymbol\xi+\boldsymbol h.
\]
因而每个块都局部等价于同一张量
\[
Z_n=
\sum_{\pi,\boldsymbol i,\boldsymbol\gamma}
e_{\pi,\boldsymbol i,\boldsymbol\gamma}^{\otimes S}
\otimes e_{\boldsymbol\gamma}^{(K)}
\otimes e_{\pi(\boldsymbol\gamma+\epsilon_{\boldsymbol i})}^{(V)}
\otimes\mathcal E_\pi(2r),
\tag{24}
\]
其中
\[
\mathcal E_\pi(d)=
\sum_{w\in[d]^n}e_w^{(K)}\otimes e_{\pi w}^{(V)}
\]
且 \((\epsilon_{\boldsymbol i})_j=\epsilon_{i_j}\)。

应用分块下界 (10)，得到
\[
\boxed{
J(U_n)\ge nL\ln(M/m)+J(Z_n).
}
\tag{25}
\]

这里的平移只在固定块估价时使用；没有假设 \(K\) 在原张量中知道 \(\boldsymbol h\)。

#### 证明第二步：差分分解产生任意矩阵

对 \(\theta\in\Lambda\)，使用其各坐标的整数代表 \(0,\ldots,q-1\)，定义
\[
B_\theta=\sum_{i=0}^{m-1}\theta_i A_i
\in\mathbb k^{r\times r}.
\]
整数系数通过自然映射 \(\mathbb Z\to\mathbb k\) 解释。

因为 \(\gamma\in G\)，加上任何 \(\epsilon_i\) 均不发生坐标绕回。因此
\[
B_{\gamma+\epsilon_i}-B_\gamma=A_i.
\tag{26}
\]

在 \(K\) 的每个数据槽，根据当地的辅助标签 \(\gamma\)，施加矩阵
\[
L_\gamma=\begin{bmatrix}-B_\gamma&I_r\end{bmatrix}.
\]
在 \(V\) 的每个数据槽，根据当地的辅助标签 \(\beta\)，施加矩阵 \(R_\beta^{\mathsf T}\)，其中
\[
R_\beta=\begin{bmatrix}I_r\\B_\beta\end{bmatrix}.
\]
辅助标签本身保留。

对于连接这两个槽的 \(2r\) 元线，输出矩阵为
\[
L_\gamma R_\beta=B_\beta-B_\gamma.
\]
特别地，当 \(\beta=\gamma+\epsilon_i\) 时，输出恰好是 \(A_i\)。

记 \(P_\pi\) 为对 \(V\) 的数据槽施加的通道排列，置
\[
\mathcal A(\pi,\boldsymbol i)
=
(\operatorname{id}\otimes P_\pi)
\left(\bigotimes_{j=1}^n A_{i_j}^{(K,V)}\right).
\]
上述局部限制将 \(Z_n\) 变为
\[
\widetilde Z_n=
\sum_{\pi,\boldsymbol i,\boldsymbol\gamma}
e_{\pi,\boldsymbol i,\boldsymbol\gamma}^{\otimes S}
\otimes e_{\boldsymbol\gamma}^{(K)}
\otimes e_{\pi(\boldsymbol\gamma+\epsilon_{\boldsymbol i})}^{(V)}
\otimes\mathcal A(\pi,\boldsymbol i).
\tag{27}
\]

注意，\(V\) 无需知道 \(i\) 或 \(\gamma\)；它只使用自己的 \(\beta\)。矩阵族也不需要满足任何秩、可逆性或交换性条件。

#### 证明第三步：将错位标签变成共同标签

目前 \(K,V\) 的辅助标签分别为 \(\gamma\) 与 \(\gamma+\epsilon_i\)，仍然错位。以下构造消除这个错位，并保留数据槽上的同一个排列。

定义整数编码
\[
b(\theta)=\sum_{i=0}^{m-1}q^i\theta_i,
\qquad x_\theta=t^{b(\theta)}\in\mathbb k(t).
\]
这是对 \(\Lambda\) 的单射编码。由无绕回条件，
\[
x_{\gamma+\epsilon_i}=x_\gamma t^{q^i}
\qquad(\gamma\in G).
\tag{28}
\]

令 \(U_R=\{0,\ldots,R-1\}\)。由 (17)，
\[
2c(R-1)+1\le P.
\]
因此，可以在 \(\mathbb k(t)\) 中选择系数 \(\lambda_\gamma\)，使
\[
\sum_{\gamma\in G}\lambda_\gamma x_\gamma^j
=
\begin{cases}
1,&j=c(R-1),\\
0,&0\le j\le2c(R-1),\ j\ne c(R-1).
\end{cases}
\tag{29}
\]
这是因为 \(x_\gamma\) 两两互异，所需 Vandermonde 矩阵具有满行秩。

选定一个控制站点 \(a_*\in S\)。下面先写出单通道的局部映射。

在 \(a_*\)，施加
\[
e_{i,\gamma}\longmapsto
\sum_{u\in U_R}
\lambda_\gamma x_\gamma^{c(R-1-u)}
t^{-q^i u}e_{i,u}.
\tag{30}
\]
在其余每个控制站点，施加
\[
e_{i,\gamma}\longmapsto
\sum_{v\in U_R}x_\gamma^v e_{i,v}.
\tag{31}
\]
在 \(K,V\) 的辅助标签槽，分别施加
\[
e_\gamma\longmapsto\sum_{w\in U_R}x_\gamma^w e_w,
\qquad
e_\beta\longmapsto\sum_{z\in U_R}x_\beta^z e_z.
\tag{32}
\]

排列标签和矩阵数据槽保持不变。

固定 \(\pi,\boldsymbol i\) 以及全部输出标签。对第 \(j\) 个输入通道，对应的 \(V\) 端标签是 \(z_{\pi(j)}\)。对 \(\gamma_j\) 求和后，该通道的系数为
\[
\begin{aligned}
&t^{q^{i_j}(z_{\pi(j)}-u_j)}
\\[-2mm]
&\quad\cdot
\sum_{\gamma\in G}
\lambda_\gamma
x_\gamma^{
c(R-1-u_j)+
\sum_{\ell\in S\setminus\{a_*\}}v_{\ell,j}
+w_j+z_{\pi(j)}
}.
\end{aligned}
\tag{33}
\]

矩阵部分 \(\mathcal A(\pi,\boldsymbol i)\) 与 \(\boldsymbol\gamma\) 无关，因此整个系数是这些单通道系数的乘积。

由 (29)，非零项必须满足
\[
\sum_{\ell\in S\setminus\{a_*\}}v_{\ell,j}
+w_j+z_{\pi(j)}=cu_j
\qquad(1\le j\le n).
\tag{34}
\]

再使用形式参数 \(\varepsilon\)，施加如下局部整数权重之和：
\[
\sum_j\left(
\sum_{\ell\in S\setminus\{a_*\}}v_{\ell,j}^2
+w_j^2+z_{\pi(j)}^2-cu_j^2
\right).
\tag{35}
\]
这个权重确实是局部的，因为
\[
\sum_jz_{\pi(j)}^2=\sum_jz_j^2,
\]
所以 \(V\) 无需知道排列。

在 (34) 的支撑上，式 (35) 等于
\[
\sum_j\left(
\sum_{\ell\in S\setminus\{a_*\}}(v_{\ell,j}-u_j)^2
+(w_j-u_j)^2+(z_{\pi(j)}-u_j)^2
\right).
\]
它是非负整数，并且恰在
\[
v_{\ell,j}=w_j=z_{\pi(j)}=u_j
\]
全部成立时为零。此时式 (33) 中额外的 \(t\) 次幂也等于 \(1\)。

因而应用引理 3，得到定义在原域上的张量
\[
\boxed{
Z_n^*=
\sum_{\pi,\boldsymbol i,\boldsymbol u}
e_{\pi,\boldsymbol i,\boldsymbol u}^{\otimes S}
\otimes e_{\boldsymbol u}^{(K)}
\otimes e_{\pi\boldsymbol u}^{(V)}
\otimes\mathcal A(\pi,\boldsymbol i),
}
\tag{36}
\]
且
\[
J(Z_n)\ge J(\widetilde Z_n)\ge J(Z_n^*).
\tag{37}
\]

这是有限模拟中最重要的一步。恢复出的矩阵数据和辅助标签受同一个 \(\pi\) 作用，没有引入第二个独立排列。

#### 证明第四步：对同类型的两个标签词作联合分块

从 \(U_R^n\) 的全部类型中，选择一个词数最大的类型。设其计数向量为
\[
(n_0,\ldots,n_{R-1}),\qquad\sum_\ell n_\ell=n,
\]
类型类记作 \(\mathcal Q\)，并置
\[
N=|\mathcal Q|=\frac{n!}{\prod_\ell n_\ell!}.
\]
由于类型数至多为 \((n+1)^R\)，有
\[
N\ge\frac{R^n}{(n+1)^R}.
\tag{38}
\]

在 (36) 中仅保留 \(\boldsymbol u\in\mathcal Q\) 的项，记
\[
\boldsymbol v=\pi\boldsymbol u.
\]

控制站点已知 \((\pi,\boldsymbol u)\)，故可以局部附加 \(\boldsymbol v\)。现在 \(\boldsymbol u\) 是 \(S\cup\{K\}\) 上的共同标签，\(\boldsymbol v\) 是 \(S\cup\{V\}\) 上的共同标签。

对每对 \(\boldsymbol u,\boldsymbol v\in\mathcal Q\)，满足
\[
\pi\boldsymbol u=\boldsymbol v
\]
的排列数均为
\[
\prod_\ell n_\ell!=\frac{n!}{N}.
\tag{39}
\]
这是因为对每个字母 \(\ell\)，其在两个词中的出现位置之间可以独立选择一个双射。

尤其重要的是，**在这个固定类型内，两个标签词 \(\boldsymbol u,\boldsymbol v\) 可以独立取遍 \(\mathcal Q\)**。

因此，可以依次应用三次分块下界：

1. 按共同标签 \(\boldsymbol u\) 分块，得到 \(W_K\ln N\)；
2. 在每个固定的 \(\boldsymbol u\) 块内，按 \(\boldsymbol v\) 分块，得到 \(W_V\ln N\)；
3. 固定两个词后，按满足 (39) 的排列标签分块，得到 \(L\ln(n!/N)\)。

最后，在固定的 \(\pi\) 块内，\(V\) 对矩阵数据槽施加一次固定的逆排列，所得张量与 \(\mathsf X(\mathbf A)^{\otimes n}\) 局部等价。

由此
\[
\begin{aligned}
J(Z_n^*)
&\ge
(W_K+W_V)\ln N
+L\ln(n!/N)+nJ(\mathsf X(\mathbf A))\\
&=
L\ln(n!)+\alpha\ln N+nJ(\mathsf X(\mathbf A)).
\end{aligned}
\tag{40}
\]

这个分块论证不要求非控制站点直接知道 \(\pi\)，也不需要在不同通道间执行依赖未知排列的数据排序。

#### 证明第五步：核算全部标签价格

结合 (21)、(25)、(37)、(40)，得到
\[
\begin{aligned}
J(T_n(2r))+n(W_K+W_V)\ln M
\ge{}&
nL\ln(M/m)+L\ln(n!)\\
&+\alpha\ln N+nJ(\mathsf X(\mathbf A)).
\end{aligned}
\]
整理为
\[
f_n(2r)\ge
n\bigl(J(\mathsf X(\mathbf A))-L\ln m\bigr)
-\alpha(n\ln M-\ln N).
\tag{41}
\]

根据 (17)、(20)，
\[
R=\left\lceil\frac{P}{2c}\right\rceil
\ge\frac{M}{4c}.
\]
再由 (38)，
\[
n\ln M-\ln N
\le n\ln(4c)+R\ln(n+1).
\]
代入 (41) 即得 (18)。∎

---

### 3.3. 消除模拟中的常数损失

固定任意矩阵族 \(\mathbf A\)，置
\[
g=J(\mathsf X(\mathbf A))-L\ln m.
\]

对任意正整数 \(k\)，将
\[
\mathsf X(\mathbf A)^{\otimes k}
\]
重新解释为一个受控矩阵族：标签数为 \(m^k\)，矩阵维数为 \(r^k\)，相应矩阵为
\[
A_{i_1}\otimes\cdots\otimes A_{i_k}.
\]
该族扣除控制价格后的增益恰为 \(kg\)。

对这一新矩阵族应用引理 6。固定 \(k\)，先令 \(n\to\infty\)，得到
\[
\liminf_{n\to\infty}\frac{f_n(2r^k)}n
\ge kg-\alpha\ln(4c).
\tag{42}
\]

令
\[
\ell_k=
\left\lceil\frac{\ln(2r^k)}{\ln D}\right\rceil.
\]
由 (11)、(12)，
\[
f_n(2r^k)\le f_n(D^{\ell_k})\le\ell_k f_n(D).
\]
所以
\[
\liminf_{n\to\infty}\frac{f_n(D)}{n\ln D}
\ge
\frac{kg-\alpha\ln(4c)}{\ell_k\ln D}.
\]
再令 \(k\to\infty\)，利用
\[
\frac{\ell_k\ln D}{k}\longrightarrow\ln r,
\]
可得
\[
\liminf_{n\to\infty}\frac{f_n(D)}{n\ln D}
\ge
\frac{J(\mathsf X(\mathbf A))-L\ln m}{\ln r}.
\tag{43}
\]

**极限次序不可颠倒。** 引理 6 中的 \(R\) 随 \(m^k\) 可以增长得很快，但对每个固定的 \(k\)，它仍是与 \(n\) 无关的有限常数。式 (42) 正是先取 \(n\to\infty\) 的结果。

式 (43) 对每一个固定的矩阵族成立，因此可以对这些实数下界取上确界。结合 (16)，得到
\[
\boxed{
\lim_{n\to\infty}\frac{f_n(D)}{n\ln D}=\mathcal C.
}
\tag{44}
\]

这已经证明极限存在，以及字母表归一化后的独立性。

---

## 4. 共同预算谱扩张

本节证明定理 1 的第二个等号。关键是同时约束一个新增站点上的控制标签以及两根线的**乘积**。

### 4.1. 任意自由扩张给出容量上界

取 \(\widehat F\in\mathscr E_F(S)\)。在 \(B\cup\{o\}\) 上考虑
\[
\Delta_{S\cup\{o\}}(m)E_{oK}(r)E_{oV}(r).
\tag{45}
\]
在 \(o\) 施加局部线性泛函
\[
e_i\otimes e_x\otimes e_y\longmapsto (A_i)_{xy}
\]
即得到旧张量 \(\mathsf X(\mathbf A)\)。

因为扩张保持旧价格，
\[
J(\mathsf X(\mathbf A))
\le L\ln m+
\bigl(\widehat d(K,o)+\widehat d(o,V)\bigr)\ln r.
\]
故
\[
\mathcal C\le \widehat d(K,o)+\widehat d(o,V).
\tag{46}
\]

反向需要构造一个满足联合预算的谱点。下面独立证明所需的精确扩张判据。

### 4.2. 同时实现有限个价格预算的判据

设
\[
B^+=B\cup\{o\}.
\]
考虑 \(B^+\) 上的张量按相互限制取等价类所成的交换半环 \(\mathcal R\)，其中加法为全直和，乘法为逐站点张量积。

对 \(Y\in\mathcal R\)，定义
\[
u_0(Y)=
\sup_{\ell}
F\bigl((\operatorname{id}_B\otimes\ell)Y\bigr),
\tag{47}
\]
其中 \(\ell\) 遍历站点 \(o\) 的所有线性泛函。

**引理 7（共同预算扩张判据）。** 给定非零张量
\[
G_1,\ldots,G_h\in\mathcal R
\]
及正实数 \(b_1,\ldots,b_h\)。以下两个条件等价：

1. 存在 \(F\) 的同尺度谱扩张 \(\widehat F\)，满足
   \[
   \widehat F(G_\nu)\le b_\nu
   \qquad(1\le\nu\le h).
   \tag{48}
   \]
2. 对所有 \(k_1,\ldots,k_h\in\mathbb Z_{\ge0}\)，有
   \[
   \boxed{
   u_0\left(\prod_{\nu=1}^hG_\nu^{k_\nu}\right)
   \le\prod_{\nu=1}^h b_\nu^{k_\nu}.
   }
   \tag{49}
   \]

**证明。**

必要性来自局部收缩的单调性、旧价格保持以及 \(\widehat F\) 的乘法性。

下面证明充分性。

#### 第一步：加性状态

称 \(u:\mathcal R\to\mathbb R_{\ge0}\) 为加性状态，如果它限制单调、对全直和可加，并且
\[
u(0)=0,\qquad u(\mathbf1)=1.
\]
暂不要求乘法性。

记 \(\mathcal K_F\) 为满足下列附加条件的加性状态集合：
\[
u(\overline A\,Y)=F(A)u(Y)
\qquad
\text{对所有旧张量 }A\text{ 和所有 }Y\in\mathcal R.
\tag{50}
\]

首先检查 \(u_0\in\mathcal K_F\)。

- 局部限制作用在旧站点时，可使用 \(F\) 的单调性；作用在 \(o\) 时，则可与 \(\ell\) 合成。因此 \(u_0\) 限制单调。
- 对 \(Y\oplus_{B^+}Z\)，站点 \(o\) 上的泛函等价于在两个分块上独立选择两个泛函。收缩后得到旧站点上的全直和，故
  \[
  u_0(Y\oplus_{B^+}Z)=u_0(Y)+u_0(Z).
  \]
  这里使用的是两个独立选择集合上和的上确界。
- 因为 \(\overline A\) 在 \(o\) 的因子是一维的，旧张量可以从收缩中提出。由 \(F\) 的乘法性，得到 (50)。
- 零与单位的归一化直接成立。

每个非零 \(Y\) 均有
\[
\mathbf1\preceq Y\preceq\Delta_{B^+}(b_Y)
\]
对某个正整数 \(b_Y\) 成立，因而所有加性状态均满足
\[
1\le u(Y)\le b_Y.
\tag{51}
\]

加性、单调性、归一化和 (50) 都是逐点拓扑下的闭条件。由闭区间直积的紧性，\(\mathcal K_F\) 是非空紧凸集。

#### 第二步：将混合幂预算升级为对所有附加张量的预算

对多重指标 \(\boldsymbol k=(k_1,\ldots,k_h)\)，简记
\[
G^{\boldsymbol k}=\prod_\nu G_\nu^{k_\nu},
\qquad
b^{\boldsymbol k}=\prod_\nu b_\nu^{k_\nu}.
\]

对 \(0<\eta<1\)，定义
\[
Z_\eta=
\sum_{\boldsymbol k\ge0}
\frac{\eta^{|\boldsymbol k|}}{b^{\boldsymbol k}}
u_0(G^{\boldsymbol k})
\]
以及
\[
u_\eta(Y)=
\frac1{Z_\eta}
\sum_{\boldsymbol k\ge0}
\frac{\eta^{|\boldsymbol k|}}{b^{\boldsymbol k}}
u_0(G^{\boldsymbol k}Y).
\tag{52}
\]

由 (49)，
\[
1\le Z_\eta\le(1-\eta)^{-h}.
\]
又因为
\[
u_0(G^{\boldsymbol k}Y)
\le b_Yu_0(G^{\boldsymbol k}),
\]
所以各坐标上的级数均收敛。

乘法保序且对全直和满足分配律，故 \(u_\eta\in\mathcal K_F\)。

对第 \(\nu\) 个指标移位，得到
\[
u_\eta(G_\nu Y)\le\frac{b_\nu}{\eta}u_\eta(Y).
\]
令 \(\eta\uparrow1\)，在紧集 \(\mathcal K_F\) 中取聚点，便知下列集合非空：
\[
\mathcal K=
\left\{u\in\mathcal K_F:
u(G_\nu Y)\le b_\nu u(Y)
\quad(\forall \nu,Y)\right\}.
\tag{53}
\]
它仍是紧凸集。

注意这里所有实数加权都作用在状态的数值上，不是在基域中对张量作实数线性组合。

#### 第三步：在保持预算的同时实现乘法性

对任意非零张量 \(Q\)，定义状态变换
\[
(\mathcal L_Q u)(Y)=\frac{u(QY)}{u(Q)}.
\]
由 (51)，分母为正。由交换性、分配律和 (53)，缩放后的状态仍属于 \(\mathcal K\)。

更一般地，在 \(\mathcal K\) 中额外规定若干个固定的方程
\[
u(Q_iY)=\lambda_i u(Y)\qquad(\forall Y)
\tag{54}
\]
后，只要所得集合 \(\mathcal K'\) 非空，它仍是紧凸集，且所有 \(\mathcal L_Q\) 都保持它。

下面证明：对任意非零 \(Q\)，在 \(\mathcal K'\) 中可以再实现一个方程
\[
u_*(QY)=\lambda u_*(Y)\qquad(\forall Y)
\tag{55}
\]
对某个 \(\lambda>0\) 成立。

任取 \(u\in\mathcal K'\)，令
\[
a_j=u(Q^j),\qquad
\lambda=\limsup_{j\to\infty}a_j^{1/j}.
\]
有
\[
1\le a_j\le b_Q^j,
\]
故 \(1\le\lambda\le b_Q\)。

置 \(d_j=a_j\lambda^{-j}\)，则
\[
\limsup_{j\to\infty}d_j^{1/j}=1.
\]
对任意 \(\varepsilon>0\)，可以选择
\[
N\ge\varepsilon^{-2},
\qquad
d_N\ge e^{-\varepsilon N/2}.
\]
定义
\[
w_j=e^{-\varepsilon|j-N|},\qquad
Z=\sum_{j\ge0}w_jd_j,
\]
以及
\[
v_\varepsilon(Y)=
\frac{\sum_{j\ge0}w_j\lambda^{-j}u(Q^jY)}{Z}.
\tag{56}
\]

这些级数由根值判别法收敛。式 (56) 是各状态
\[
Y\longmapsto u(Q^jY)/a_j
\]
的凸组合，因此属于 \(\mathcal K'\)。

对求和指标移位，并利用
\[
e^{-\varepsilon}\le \frac{w_{j-1}}{w_j}
\le e^\varepsilon\qquad(j\ge1),
\]
得到
\[
\left|\lambda^{-1}v_\varepsilon(QY)-v_\varepsilon(Y)\right|
\le
(e^\varepsilon-1)v_\varepsilon(Y)+\frac{w_0u(Y)}Z.
\]
由于
\[
Z\ge d_N\ge e^{-\varepsilon N/2},
\qquad
\frac{w_0}{Z}\le e^{-\varepsilon N/2},
\]
右端对每个固定的 \(Y\) 都趋于零。

令 \(\varepsilon\downarrow0\)，取逐点聚点，即得到 (55)。若站点张量的指标集不可数，这里的聚点按子网理解，不要求序列紧性。

对任意有限个非零张量 \(Q_1,\ldots,Q_t\)，可以依次使用这个构造，每一次保留先前得到的固定方程。由于 \(u(\mathbf1)=1\)，所得方程的特征值必为 \(u(Q_i)\)。

因此，闭集
\[
\{u\in\mathcal K:u(QY)=u(Q)u(Y)\ \forall Y\}
\]
随非零 \(Q\) 变化具有有限交性质。由紧性，所有这些闭集的交非空。

取交中的一个状态 \(\widehat F\)。它对全部张量乘法、对全直和加法、限制单调、单位归一化，因此是普通谱点。式 (50) 说明它保持旧谱点，而式 (53) 在 \(Y=\mathbf1\) 处给出 (48)。

充分性得证。∎

这个判据的要点是：**共同预算的充分条件必须覆盖所有混合幂，而不只是每个指定张量分别的幂。** 证明没有把不同张量分别最优的谱点并成一个谱点。

### 4.3. 将扩张判据应用于矩阵容量

取
\[
G_1=\Delta_{S\cup\{o\}}(2),
\qquad
G_2=E_{oK}(2)E_{oV}(2).
\tag{57}
\]

对任意 \(j,k\ge0\)，张量 \(G_1^jG_2^k\) 与下式局部等价：
\[
\Delta_{S\cup\{o\}}(2^j)
E_{oK}(2^k)E_{oV}(2^k).
\]
在 \(o\) 施加任意线性泛函，恰好产生一个标签数为 \(2^j\)、矩阵维数为 \(2^k\) 的受控矩阵族。

当 \(k\ge1\) 时，由 (1)，
\[
u_0(G_1^jG_2^k)\le2^{jL+k\mathcal C}.
\tag{58}
\]
当 \(k=0\) 时，收缩所得张量只是带系数的控制对角张量，是 \(\Delta_S(2^j)\) 的限制，故 (58) 仍成立。

引理 7 现在适用，取
\[
b_1=2^L,\qquad b_2=2^{\mathcal C}.
\]
得到一个同尺度扩张 \(\widehat F\)，满足
\[
\widehat F(G_1)\le2^L,\qquad
\widehat F(G_2)\le2^{\mathcal C}.
\]

第一式结合删除新增控制副本所给出的反向不等式，得到
\[
\widehat W(S\cup\{o\})=L.
\]
第二式由乘法性得到
\[
\widehat d(K,o)+\widehat d(o,V)\le\mathcal C.
\tag{59}
\]

与 (46) 比较，式 (59) 必为等号。因此
\[
\boxed{
\mathcal C=
\min_{\widehat F\in\mathscr E_F(S)}
\bigl(\widehat d(K,o)+\widehat d(o,V)\bigr).
}
\tag{60}
\]

结合 (44)，定理 1 得证。∎

特别值得强调的是，式 (57) 中的第二个预算指定的是**两根线的乘积**。如果改为分别最小化两根线，就只能得到两个单端容量之和，不能推出 (60)。

---

## 5. 两个控制站点的谱线段：直接的代数证明

现在取
\[
S=\{a,b\},\qquad L=d(a,b).
\]

Chessa 的《Hidden permutations and free copies in the asymptotic spectrum of tensors》2612.04680v1，Lemma 6 使用共正不等式及谱空间几何证明自由集等于线段；Proposition 7 使用预先加入网格的方法比较不同实现。

本节给出一条独立的代数路线。第一个引理刻画自由性，第二个引理证明任何两个满足中间点距离等式的站点之间的距离都被唯一确定。这两个引理也适用于后面构造的、尚未选取几何实现的有限谱扩张。

### 5.1. 三点自由性等价于三角等号

**引理 8（三点自由性）。** 对任意普通谱点及任意三个站点 \(a,b,z\)，有
\[
\boxed{
W(\{a,b,z\})=d(a,b)
\quad\Longleftrightarrow\quad
d(a,z)+d(z,b)=d(a,b).
}
\tag{61}
\]

**证明。**

站点重合的情形直接成立。以下设形式站点互异，记
\[
w=W(\{a,b,z\}),\qquad
u=d(a,z),\qquad v=d(z,b).
\]

#### 方向一：三角等号推出自由性

先证明
\[
2w\le L+u+v.
\tag{62}
\]

考虑三根独立的 \(q\) 元线
\[
E_{ab}(q)E_{bz}(q)E_{za}(q),
\]
分别以 \(i,j,k\in\{0,\ldots,q-1\}\) 为标签。

三个站点分别知道 \((i,k),(i,j),(j,k)\)。因此
\[
(i+j-k)^2=(i+j)^2+(k^2-2ik)-2jk
\]
是局部整数权重之和。

使用引理 3 作权重退化，保留 \(i+j=k\) 的项。共有
\[
q(q+1)/2
\]
个这样的三元组，并且每个站点的局部标签对都唯一确定整个三元组。因而保留的张量局部等价于
\[
\Delta_{\{a,b,z\}}\bigl(q(q+1)/2\bigr).
\]
由价格单调性，
\[
w\ln\bigl(q(q+1)/2\bigr)\le(L+u+v)\ln q.
\]
令 \(q\to\infty\)，得到 (62)。

若 \(u+v=L\)，则 (62) 给出 \(w\le L\)，而删除标签副本给出 \(w\ge L\)。故 \(w=L\)。

#### 方向二：自由性推出三角等号

设 \(w=L\)。

对任意正偶整数 \(q\ge2\)，考察三阶张量
\[
C_q=
\sum_{i=1}^q
\bigl(
e_i^{(a)}e_i^{(b)}e_0^{(z)}
+e_i^{(a)}e_0^{(b)}e_i^{(z)}
+e_0^{(a)}e_i^{(b)}e_i^{(z)}
\bigr),
\tag{63}
\]
其中相邻形式槽的乘积表示张量积。

令 \(v_0=\sum_{i=1}^q e_i\)。考虑 Laurent 参数表达式
\[
\varepsilon^{-2}\left[
\sum_{i=1}^q(e_0+\varepsilon e_i)^{\otimes3}
-\varepsilon^{-1}(e_0+\varepsilon^2v_0)^{\otimes3}
+(\varepsilon^{-1}-q)e_0^{\otimes3}
\right].
\tag{64}
\]
括号内的负一次项、常数项和一次项相消，二次项恰为 \(C_q\)。因此 (64) 的全部坐标均为 \(\varepsilon\) 的多项式，常数项为 \(C_q\)。

表达式 (64) 是 \(q+2\) 个简单张量之和，故由引理 3，
\[
J(C_q)\le w\ln(q+2).
\tag{65}
\]

接下来对 \(C_q^{\otimes q}\) 作局部坐标限制：

- 在 \(a\)，要求恰有一个零标签，且零标签位于前 \(q/2\) 个位置；
- 在 \(b\)，要求恰有一个零标签，且零标签位于后 \(q/2\) 个位置；
- 在 \(z\)，要求非零标签恰好位于某对位置
  \[
  \{j,j+q/2\},\qquad1\le j\le q/2.
  \]

在 (63) 的每个通道中恰有一个站点的标签为零。上述三个局部条件因此强制 \(a\) 的零位置为 \(j\)，\(b\) 的零位置为 \(j+q/2\)。

三个站点都能从各自的局部标签读出 \(j\)。固定 \(j\) 后，两个特殊位置分别给出一根 \(bz\) 线和一根 \(az\) 线，其余 \(q-2\) 个位置均给出 \(ab\) 线。

进行依赖本地可读标签 \(j\) 的重排后，所得张量为
\[
\Delta_{\{a,b,z\}}(q/2)
E_{ab}(q)^{\otimes(q-2)}
E_{az}(q)E_{bz}(q).
\]
因此
\[
w\ln(q/2)+(q-2)L\ln q+(u+v)\ln q
\le qJ(C_q).
\]
结合 (65) 及 \(w=L\)，得到
\[
u+v
\le L+
L\frac{q\ln(1+2/q)+\ln2}{\ln q}.
\]
令 \(q\to\infty\) 沿偶整数趋于无穷。由于
\[
q\ln(1+2/q)\le2,
\]
得到 \(u+v\le L\)。

三角不等式给出 \(u+v\ge L\)，故 \(u+v=L\)。∎

这一证明不要求 \(q\) 在基域中可逆。式 (64) 中的整数系数在基域中解释，而标签个数和整数指数仍按普通整数计算。

---

### 5.2. 外代数望远镜恒等式与中间点唯一性

下面证明一个比直接使用三角不等式强得多的结论。

**引理 9（谱线段距离刚性）。** 设 \(F\) 为任意普通归一化谱点，四个站点 \(a,b,x,y\) 满足
\[
d(a,x)+d(x,b)
=d(a,y)+d(y,b)
=d(a,b)=L.
\tag{66}
\]
则
\[
\boxed{
d(x,y)=|d(a,x)-d(a,y)|.
}
\tag{67}
\]

特别地，若 \(x,y\) 到两个端点的距离分别相同，则 \(d(x,y)=0\)。

**证明。**

记
\[
s_x=d(a,x),\qquad s_y=d(a,y).
\]
由 (66)，
\[
d(b,x)=L-s_x,\qquad d(b,y)=L-s_y.
\]

我们将使用任意大的整数
\[
r=2^m,\qquad m\ge1.
\]

#### 第一步：外代数算子

令 \(H=\mathbb k^r\)，取标准基 \(e_1,\ldots,e_r\)。记
\[
U_p=\bigwedge^p H,\qquad
h_p=\dim U_p=\binom rp
\qquad(0\le p\le r).
\]
在范围外令 \(U_p=0\)。

定义外乘算子和收缩算子
\[
R_i(v)=e_i\wedge v,\qquad
D_j=\iota_{e_j^*}.
\]
在全部外代数上，它们满足
\[
D_jR_i+R_iD_j=\delta_{ij}\operatorname{Id}.
\tag{68}
\]

式 (68) 可以在有序外基上直接验证：收缩算子按带符号的删除位置作用，含有 \(e_j\) 的新增项给出克罗内克符号，其余项两两相消。该验证在特征 \(2\) 中同样成立。

记
\[
N_{ij}^{(p)}=R_iD_j|_{U_p}.
\]
于是
\[
N_{ij}^{(0)}=0,\qquad
N_{ij}^{(r)}=\delta_{ij}\operatorname{Id}_{U_r}.
\tag{69}
\]

在两个外代数的普通张量积上定义
\[
P=\sum_{\ell=1}^rR_\ell\otimes D_\ell,
\qquad C_{ij}=D_j\otimes R_i.
\]
由 (68)，
\[
\begin{aligned}
C_{ij}P
&=I\otimes R_iD_j
-\sum_\ell R_\ell D_j\otimes R_iD_\ell,\\
PC_{ij}
&=R_iD_j\otimes I
-\sum_\ell R_\ell D_j\otimes R_iD_\ell.
\end{aligned}
\]
相减得到
\[
\boxed{
C_{ij}P-PC_{ij}
=I\otimes R_iD_j-R_iD_j\otimes I.
}
\tag{70}
\]

#### 第二步：选择外次数链并望远镜求和

取严格递增的次数链
\[
\mathcal P=
\{0,1,2,4,\ldots,r/2\}
\cup
\{r-p:p\in\{0,1,2,4,\ldots,r/2\}\},
\]
按从小到大排列并删除重复值。

它从 \(0\) 到 \(r\)，有 \(2m\) 对相邻次数。对任意相邻的 \(p<q\)，均有
\[
\frac q{p+1}\le2,\qquad
\frac{r-p}{r-q+1}\le2.
\tag{71}
\]

置
\[
\mathcal V=\bigotimes_{p\in\mathcal P}U_p,
\qquad
M_0=\dim\mathcal V=\prod_{p\in\mathcal P}h_p.
\]

将 (70) 限制在 \(U_p\otimes U_q\) 上，并在 \(\mathcal V\) 的其余因子上作用恒等映射。将所得两个算子分别记为
\[
A_{ij}^{p,q},\qquad B_{ij}^{p,q},
\]
其中
\[
A_{ij}^{p,q}=C_{ij}P,\qquad B_{ij}^{p,q}=PC_{ij}
\]
表示相应次数上的限制及其恒等扩充。

沿 \(\mathcal P\) 中的相邻次数求和，式 (70) 右端望远镜相消。由 (69)，
\[
\boxed{
\sum_{p\to q}
\bigl(A_{ij}^{p,q}-B_{ij}^{p,q}\bigr)
=\delta_{ij}\operatorname{Id}_{\mathcal V}.
}
\tag{72}
\]

#### 第三步：把算子恒等式解释成张量分解

对一族矩阵 \(M_{ij}\in\operatorname{End}(\mathcal V)\)，定义
\[
\mathcal Y(M)=
\sum_{i,j=1}^r\sum_{\alpha,\beta=1}^{M_0}
(M_{ij})_{\alpha\beta}
e_\alpha^{(a)}\otimes e_\beta^{(b)}
\otimes e_j^{(x)}\otimes e_i^{(y)}.
\]
因而
\[
\mathcal Y(\delta_{ij}\operatorname{Id}_{\mathcal V})
=E_{ab}(M_0)E_{xy}(r).
\tag{73}
\]

对于固定的相邻次数 \(p<q\)，算子 \(C_{ij}P\) 的分解为
\[
U_p\otimes U_q
\xrightarrow{\ P\ }
U_{p+1}\otimes U_{q-1}
\xrightarrow{\ D_j\otimes R_i\ }
U_p\otimes U_q.
\]
因此 \(\mathcal Y(A^{p,q})\) 是下列线乘积的局部限制：
\[
E_{ab}\left(\frac{M_0}{h_ph_q}\right)
E_{ax}(h_p)E_{bx}(h_{p+1})
E_{ay}(h_q)E_{by}(h_{q-1}).
\tag{74}
\]

具体地，在 \(b\) 使用 \(P\) 的转置矩阵将两根当地线的端点组合为输入坐标；在 \(x\) 使用 \(D_j\) 的矩阵系数，以 \(j\) 作为输出标签；在 \(y\) 使用 \(R_i\) 的矩阵系数，以 \(i\) 作为输出标签；其余外代数因子由第一根 \(ab\) 线直接提供。这样收缩得到的系数正是 \(C_{ij}P\) 的矩阵元。

同理，若 \(p>0,q<r\)，则 \(\mathcal Y(B^{p,q})\) 是
\[
E_{ab}\left(\frac{M_0}{h_ph_q}\right)
E_{ax}(h_{p-1})E_{bx}(h_p)
E_{ay}(h_{q+1})E_{by}(h_q)
\tag{75}
\]
的局部限制。这里 \(P\) 位于 \(a\) 端，先由 \(x,y\) 给出 \(D_j\otimes R_i\)，再由 \(a\) 施加 \(P\)。

当 \(p=0\) 或 \(q=r\) 时，\(B^{p,q}=0\)，不需要 (75)。

#### 第四步：估计每一项的价格

由 (74)，
\[
\begin{aligned}
J(\mathcal Y(A^{p,q}))
\le{}&L\ln M_0\\
&+(L-s_x)\ln\frac{r-p}{p+1}
+(L-s_y)\ln\frac q{r-q+1}.
\end{aligned}
\tag{76}
\]
由 (75)，非零的第二类项满足
\[
\begin{aligned}
J(\mathcal Y(B^{p,q}))
\le{}&L\ln M_0\\
&+s_x\ln\frac p{r-p+1}
+s_y\ln\frac{r-q}{q+1}.
\end{aligned}
\tag{77}
\]

使用如下初等估计：若 \(0\le c_1,c_2\le L\)，\(0<u,v\le r\) 且 \(uv\le4\)，则
\[
c_1\ln u+c_2\ln v
\le L\ln4+|c_1-c_2|\ln r.
\tag{78}
\]
事实上，左端可以写成
\[
\min(c_1,c_2)\ln(uv)
+(c_1-c_2)_+\ln u
+(c_2-c_1)_+\ln v.
\]

对 (76) 中的两个比值，由 (71)，其乘积至多为 \(4\)；对 (77) 中的两个比值，其乘积至多为 \(1\)。每个单独比值均不超过 \(r\)。

因此，两类非零项的价格均至多为
\[
L\ln M_0+|s_x-s_y|\ln r+L\ln4.
\tag{79}
\]

#### 第五步：令外代数维数增长

由 (72)、(73)，目标张量 \(E_{ab}(M_0)E_{xy}(r)\) 是至多 \(4m\) 个上述张量的带符号普通和。

使用 (6) 和 (79)，得到
\[
L\ln M_0+d(x,y)\ln r
\le
L\ln M_0+|s_x-s_y|\ln r
+L\ln4+\ln(4m).
\]
由于 \(r=2^m\)，
\[
d(x,y)
\le |s_x-s_y|
+\frac{L\ln4+\ln(4m)}{m\ln2}.
\]
令 \(m\to\infty\)，得到
\[
d(x,y)\le |s_x-s_y|.
\]
反向不等式是三角不等式的直接推论。

引理得证。∎

上述论证仅使用外代数的整数系数恒等式、局部限制、谱点乘法性和普通和的价格上界。特别地，它没有把四点配置假定为欧氏配置。

---

## 6. 从共同自由扩张点回到原线段

现在证明定理 2。

### 6.1. 给定线段坐标的谱扩张存在且唯一

先证明一个比本题所需稍强的命题。

**命题 10（谱线段插点的唯一性）。** 固定普通谱点 \(F\)、两个站点 \(a,b\) 及
\[
L=d(a,b).
\]
对每个 \(t\in[0,1]\)，存在唯一的同尺度谱扩张 \(F_t\) 到 \(B\cup\{o\}\)，满足
\[
d_{F_t}(a,o)=tL,\qquad
d_{F_t}(o,b)=(1-t)L.
\tag{80}
\]

这里的唯一性是对所有张量的谱点数值而言，而不只是对成对线距离而言。

**证明。**

#### 存在性

在引理 7 中取
\[
G_1=E_{ao}(2),\qquad G_2=E_{bo}(2),
\]
以及
\[
b_1=2^{tL},\qquad b_2=2^{(1-t)L}.
\]

对 \(G_1^jG_2^k\) 在 \(o\) 进行任意收缩，得到一个 \(2^j\times2^k\) 的矩阵，位于 \(a,b\)。其秩至多为 \(2^{\min(j,k)}\)。

任一秩为 \(r\) 的非零矩阵通过行、列基变换与 \(E_{ab}(r)\) 相互限制，因此其谱点值为 \(r^L\)。于是
\[
u_0(G_1^jG_2^k)
\le2^{L\min(j,k)}
\le2^{L(tj+(1-t)k)}.
\]
引理 7 给出一个扩张，使两段距离分别至多为 \(tL,(1-t)L\)。

但两段距离之和至少为 \(L\)，所以两个上界都必须达到。这证明了存在性。

#### 唯一性

设 \(F_1,F_2\) 是两个满足 (80) 的扩张，将其新增站点分别记为 \(o_1,o_2\)。

任选一个非零张量 \(Y\)，支持在 \(B\cup\{o_2\}\) 上。

以 \(F_1\) 为旧谱点，向 \(B\cup\{o_1\}\) 再添加站点 \(o_2\)。在引理 7 中选择三个预算张量
\[
G_1=E_{ao_2}(2),\qquad
G_2=E_{bo_2}(2),\qquad
G_3=Y,
\]
其中在 \(o_1\) 均补一维因子，并取预算
\[
b_\nu=F_2(G_\nu).
\]

对这些张量的任意混合幂，在 \(o_2\) 施加线性泛函，所得张量只使用 \(B\) 的旧站点。它在 \(F_1\) 和 \(F_2\) 下的价格相同，且不超过该混合幂在 \(F_2\) 下的价格。因此
\[
u_0^{F_1}\left(\prod_{\nu=1}^3G_\nu^{k_\nu}\right)
\le
\prod_{\nu=1}^3 F_2(G_\nu)^{k_\nu}.
\]

引理 7 给出 \(F_1\) 的同尺度扩张 \(\Phi\)，同时满足三个预算。

前两个预算和三角不等式强制
\[
d_\Phi(a,o_2)=tL,\qquad
d_\Phi(o_2,b)=(1-t)L.
\]
而 \(o_1\) 已经满足相同的等式。

现在两个中间点位于同一个有限谱点 \(\Phi\) 中，故引理 9 给出
\[
d_\Phi(o_1,o_2)=0.
\]

由零距离搬运规则 (4)，若将 \(Y\) 的 \(o_2\) 槽移到 \(o_1\)，所得张量记为 \(Y'\)，则
\[
F_1(Y')=\Phi(Y)\le F_2(Y).
\]
交换 \(F_1,F_2\) 的角色，得到反向不等式。

因为 \(Y\) 任意，两个扩张在重命名新增站点后完全相同。∎

这个证明中的联合扩张 \(\Phi\) 可以依赖于测试张量 \(Y\)。唯一性只要求对每个 \(Y\) 得到双向价格比较，不要求事先存在一个同时为所有 \(Y\) 最优的联合扩张。

### 6.2. 超出旧站点的线段点保持归一化尺度

设 \(X\) 为题设给定的完备测地谱实现。在其中取
\[
z_t=[a,b]_t,\qquad 0\le t\le1.
\]
由测地线的定义，
\[
d_X(a,z_t)=tL,\qquad d_X(z_t,b)=(1-t)L.
\]

在有限配置 \(B\cup\{z_t\}\) 上，谱实现给出的价格可能先表示为某个普通谱点对数的正倍数。引理 8 是齐次的，故适用于这个价格，给出
\[
W_X(\{a,b,z_t\})=L.
\tag{81}
\]

将引理 4 应用于旧全对角张量 \(\Delta_B(2)\)，使用其在 \(\{a,b\}\) 上已有的共同标签，在 \(z_t\) 处添加一份副本。由于 (81)，价格增量至多为零。

删除该副本给出反向不等式，因此
\[
W_X(B\cup\{z_t\})=W(B)=1.
\tag{82}
\]

于是，在旧站点及 \(z_t\) 上，给定谱实现的价格恰好来自一个普通归一化同尺度扩张。其两个端点距离满足 (80)。

如果 \(z_t\) 已与某个旧站点重合，可以取一个形式副本站点。将形式上重合的站点合并后计算价格，得到同样的结论。全直和在合并后产生的混合坐标块均未使用，可以通过局部包含与投影删除，故仍满足全直和加性。

由命题 10，这个扩张正是唯一的 \(F_t\)。特别地，
\[
d_{F_t}(K,o)=d_X(K,z_t),
\qquad
d_{F_t}(V,o)=d_X(V,z_t).
\tag{83}
\]

### 6.3. 精确识别全部自由扩张

任取 \(\widehat F\in\mathscr E_F(\{a,b\})\)。由引理 8，
\[
\widehat d(a,o)+\widehat d(o,b)=L.
\]
因为 \(L>0\)，可以定义
\[
t=\frac{\widehat d(a,o)}L\in[0,1].
\]
于是 \(\widehat F\) 满足命题 10 的距离条件，故
\[
\widehat F=F_t.
\]

反过来，每个 \(F_t\) 都由引理 8 满足
\[
W_{F_t}(\{a,b,o\})=L,
\]
所以都是自由扩张。

因此，在新增站点的名称固定后，
\[
\boxed{
\mathscr E_F(\{a,b\})=\{F_t:0\le t\le1\}.
}
\tag{84}
\]

将 (83)、(84) 代入定理 1，得到
\[
\begin{aligned}
\lim_{n\to\infty}\frac{f_n(D)}{n\ln D}
&=
\min_{0\le t\le1}
\bigl(d_{F_t}(K,o)+d_{F_t}(o,V)\bigr)\\
&=
\min_{0\le t\le1}
\bigl(d_X(K,z_t)+d_X(z_t,V)\bigr)\\
&=
\min_{z\in[a,b]}
\bigl(d_X(K,z)+d_X(z,V)\bigr).
\end{aligned}
\]
最后一个最小值存在，因为测地线段是紧区间的等距像，距离函数连续。

**定理 2 得证。** ∎

---

## 7. 为什么这一步解决了不同投影的困难

记
\[
M_K=\min_{z\in I}d(K,z),\qquad
M_V=\min_{z\in I}d(V,z).
\]

两个独立的受控向量测试给出的下界为
\[
M_K+M_V
=
\min_{p,q\in I}\bigl(d(K,p)+d(q,V)\bigr).
\tag{85}
\]

真正需要证明的值为
\[
\delta_X(K,V)
=
\min_{z\in I}\bigl(d(K,z)+d(z,V)\bigr).
\tag{86}
\]

当两个投影不同时，从 (85) 到 (86) 不能通过交换两个最小值与加法得到。

本证明中的代数区别是：

- 单端测试在新增站点上只提供一根线；
- 联合测试在同一个新增站点上提供
  \[
  E_{oK}(r)E_{oV}(r);
  \]
- 在该站点进行任意联合线性收缩，得到所有矩阵 \(A_i\)，而不只是形如 \(u_i\otimes v_i\) 的秩一矩阵。

引理 6 证明，这些联合测试已经由单根隐排列线的渐近价格控制。

引理 7 则把全部联合测试的上界转化为一个普通谱点中的同一站点预算
\[
\widehat d(K,o)+\widehat d(o,V)\le\mathcal C.
\]

最后，命题 10 把该共同站点唯一地识别为给定线段上的一个坐标。

因而，两个端点选择不同接触点所造成的代价差异，是由**非秩一的受控矩阵族**检测出来的，而不是由某个预先存在的平面反射构造检测出来的。

---

## 8. 推论：有限多根线共用同一个隐排列

上述方法还可以处理同一个排列作用于一列不同的线。这给出与所附 Chessa 第一篇 Theorem 23 相对应的、无需平面假设的变分结论。

**定理 11（共用排列的联合加法公式）。** 对任意非空控制集 \(S\)，固定有限列表
\[
(K_\nu,V_\nu,D_\nu),\qquad1\le\nu\le h,
\]
其中 \(K_\nu,V_\nu\in B\)，\(D_\nu\ge2\)。允许站点和整根线重复。

定义
\[
\mathfrak T_n(\mathbf D)=
\sum_{\pi\in\mathfrak S_n}
e_\pi^{\otimes S}
\otimes
\bigotimes_{\nu=1}^h
\left(
\sum_{w\in[D_\nu]^n}e_w^{(K_\nu)}
\otimes e_{\pi w}^{(V_\nu)}
\right).
\]
则
\[
\boxed{
\lim_{n\to\infty}
\frac{J(\mathfrak T_n(\mathbf D))-L\ln(n!)}n
=
\sum_{\nu=1}^h
\mathcal C_F(S;K_\nu,V_\nu)\ln D_\nu.
}
\tag{87}
\]

特别地，对于双控制点，
\[
\lim_{n\to\infty}
\frac{J(\mathfrak T_n(\mathbf D))-L\ln(n!)}n
=
\sum_{\nu=1}^h
\ln D_\nu
\min_{z\in I}\bigl(d(K_\nu,z)+d(z,V_\nu)\bigr).
\tag{88}
\]

不同线可以具有不同的最优接触点；每根线自身的两个端点则通过同一个接触点计价。

**证明。**

记
\[
\mathfrak f_n(\mathbf D)
=J(\mathfrak T_n(\mathbf D))-L\ln(n!).
\]
按 (11) 的相对排列分块方法，对 \(h\) 个独立排列相对于第一个排列的全部相对排列进行分块，得到
\[
\mathfrak f_n(\mathbf D)
\le\sum_{\nu=1}^h f_{n,\nu}(D_\nu).
\tag{89}
\]
同一方法还给出
\[
\mathfrak f_n(D_1^\ell,\ldots,D_h^\ell)
\le\ell\mathfrak f_n(\mathbf D).
\tag{90}
\]

由定理 1，(89) 已给出所需的渐近上界。

为证明下界，对每根线分别选取受控矩阵测试 \(\mathsf X_\nu\)，记相应参数为
\[
m_\nu,r_\nu,M_\nu,R_\nu,
\]
并置
\[
\begin{gathered}
g_\nu=J(\mathsf X_\nu)-L\ln m_\nu,\\
W_{K_\nu}=W(S\cup\{K_\nu\}),\qquad
W_{V_\nu}=W(S\cup\{V_\nu\}),\\
\alpha_\nu=W_{K_\nu}+W_{V_\nu}-L.
\end{gathered}
\]

对第 3 节有限模拟的前三步，在每根线上分别使用独立的辅助标签，同时保留同一个 \(\pi\)。

这些操作是合法的，因为：

- 每个控制站点都知道同一个 \(\pi\) 和所有辅助标签；
- 每个端点上的局部映射只使用该线的当地辅助标签；
- 各线的矩阵收缩及式 (33) 的插值系数分别因子化；
- 平方权重的总和可以取所有线、所有通道的非负权重之和。

因此得到 (36) 的多线版本，其中第 \(\nu\) 根线的辅助标签词为
\[
\boldsymbol u_\nu,\qquad
\boldsymbol v_\nu=\pi\boldsymbol u_\nu.
\]

此时不能直接假定不同线的两端标签词组合可以任意独立选择，因为它们受到同一个排列约束。为此使用联合类型。

令
\[
R_*=\prod_{\nu=1}^h R_\nu.
\]
将所有 \(\boldsymbol u_\nu\) 逐通道合并为一个 \(R_*\) 元词 \(\boldsymbol u\)，类似地得到 \(\boldsymbol v=\pi\boldsymbol u\)。

选择最大的联合类型类，记其大小为 \(N\)。于是
\[
N\ge\frac{R_*^n}{(n+1)^{R_*}}.
\tag{91}
\]
在该联合类型内，每对 \((\boldsymbol u,\boldsymbol v)\) 都有 \(n!/N\) 个相容排列。

将每个 \(\boldsymbol u_\nu\) 从 \(S\cup\{K_\nu\}\) 复制到全部 \(B\)，将每个 \(\boldsymbol v_\nu\) 从 \(S\cup\{V_\nu\}\) 复制到全部 \(B\)。由引理 4，总增加价格至多为
\[
n\sum_\nu
(2-W_{K_\nu}-W_{V_\nu})\ln R_\nu.
\tag{92}
\]

复制后，联合词对形成 \(N^2\) 个全直和块。固定词对后，按相容排列应用 (10)，其价格至少为
\[
L\ln(n!/N)+n\sum_\nu J(\mathsf X_\nu).
\]
这里固定排列之后，可以在各个 \(V_\nu\) 端分别撤销在其数据槽上的排列。

因此，多线版本的 \(Z_n^*\) 价格至少为
\[
\begin{aligned}
L\ln(n!)
&+(2-L)\ln N+n\sum_\nu J(\mathsf X_\nu)\\
&-n\sum_\nu(2-W_{K_\nu}-W_{V_\nu})\ln R_\nu.
\end{aligned}
\tag{93}
\]

结合各线的辅助标签输入价格及 \(\boldsymbol h_\nu\) 分块回收价格，利用 (91)，得到
\[
\begin{aligned}
\frac{\mathfrak f_n(2r_1,\ldots,2r_h)}n
\ge{}&
\sum_\nu\bigl(g_\nu-\alpha_\nu\ln(4c)\bigr)\\
&-(2-L)\frac{R_*\ln(n+1)}n.
\end{aligned}
\tag{94}
\]

现在取充分大的整数 \(\ell\)，并令
\[
k_\nu(\ell)=
\left\lfloor
\frac{\ell\ln D_\nu-\ln2}{\ln r_\nu}
\right\rfloor.
\]
对每根线使用 \(\mathsf X_\nu^{\otimes k_\nu(\ell)}\) 作为测试。此时
\[
2r_\nu^{k_\nu(\ell)}\le D_\nu^\ell.
\]

由字母表单调性及 (90)，固定 \(\ell\) 后先令 \(n\to\infty\)，式 (94) 给出
\[
\liminf_{n\to\infty}\frac{\mathfrak f_n(\mathbf D)}n
\ge
\frac1\ell\sum_\nu
\bigl(k_\nu(\ell)g_\nu-\alpha_\nu\ln(4c)\bigr).
\]
再令 \(\ell\to\infty\)，得到
\[
\liminf_{n\to\infty}\frac{\mathfrak f_n(\mathbf D)}n
\ge
\sum_\nu\frac{g_\nu}{\ln r_\nu}\ln D_\nu.
\]

最后，在固定的原谱点 \(F\) 下，对每根线分别选择任意逼近其容量的矩阵测试。由于列表有限，可以同时选择这些测试。这并非对谱点作分别最优化。

结合 (89)，证明 (87)。式 (88) 是定理 2 的直接推论。∎

---

## 9. 推论：固定字母表下的一致收敛

以下结果不是证明题设等式所必需的，但能够进一步明确误差项的量词。

**定理 12（一致性）。** 对每个固定整数 \(D\ge2\) 和每个 \(\varepsilon>0\)，存在整数 \(N(D,\varepsilon)\)，使对所有域、所有有限站点集、所有普通归一化谱点、所有双控制点及端点配置，只要 \(n\ge N(D,\varepsilon)\)，就有
\[
0\le
\mathcal C_F(\{a,b\};K,V)
-\frac{f_n(D)}{n\ln D}
\le\varepsilon.
\tag{95}
\]

当 \(d(a,b)>0\) 时，容量可以替换为题设线段上的最短绕行值。

**证明。**

#### 第一步：约化到至多四个站点

设 \(A\subseteq B\) 为正宽度子集，\(w=W(A)>0\)。对 \(A\)-张量 \(Y\)，定义
\[
F_A(Y)=F(\overline Y)^{1/w},
\]
其中在 \(B\setminus A\) 补一维因子。

单调性和乘法性直接成立。为验证全直和加性，考虑 \(Y\oplus_A Z\) 的 \(k\) 次张量幂。按选取 \(Y\) 的次数 \(j\) 分类，每个类型块与
\[
\Delta_A\left(\binom kj\right)Y^{\otimes j}Z^{\otimes(k-j)}
\]
局部等价。

于是，对 \(u=F_A(Y),v=F_A(Z)\)，有
\[
\max_j\left(\binom kj u^jv^{k-j}\right)^w
\le F\bigl(\overline{Y\oplus_A Z}\bigr)^k
\le
(k+1)\max_j\left(\binom kj u^jv^{k-j}\right)^w.
\]
左端由保留一个类型块得到，右端由普通和上界得到。

又因为
\[
\max_j\binom kj u^jv^{k-j}
\le(u+v)^k
\le(k+1)\max_j\binom kj u^jv^{k-j},
\]
取 \(k\) 次方根并令 \(k\to\infty\)，得到
\[
F_A(Y\oplus_A Z)=F_A(Y)+F_A(Z).
\]
因此 \(F_A\) 是普通归一化谱点。

取 \(A=\{a,b,K,V\}\)。所有测试张量只使用 \(A\)，故容量和 \(f_n\) 都按因子 \(w\le1\) 从 \(F_A\) 缩放到 \(F\)。若 \(w=0\)，则所有相关价格均为零。

所以只需证明至多四个站点、固定角色重合模式下的一致性。

#### 第二步：用谱点超极限排除非一致收敛

反设存在固定 \(D,\varepsilon>0\)，以及域 \(\mathbb k_i\)、归一化谱点 \(F_i\) 和整数 \(n_i\to\infty\)，满足
\[
\mathcal C_i-\frac{f_{n_i}^{F_i}(D)}{n_i\ln D}>\varepsilon.
\tag{96}
\]
取子列后可设站点数及角色分配相同。

取自然数集上的一个非主超滤子 \(\mathcal U\)，令
\[
\mathbb k_*=\prod_{\mathcal U}\mathbb k_i.
\]
对任意固定有限格式的 \(\mathbb k_*\)-张量 \(Y\)，逐坐标选择代表 \(Y_i\)，定义
\[
F_*(Y)=\lim_{\mathcal U}F_i(Y_i).
\tag{97}
\]

对固定格式，各谱点值被该格式的一个共同有限秩上界所控制，因此上述实数超极限存在。定义不依赖代表的选择，因为坐标数有限。

任一有限局部线性映射也可以逐坐标取代表，因而局部限制单调性通过超极限保持。张量积和直和均由有限坐标运算给出，故乘法性和全直和加性也保持。零与单位的归一化同样保持。

因此 \(F_*\) 是 \(\mathbb k_*\) 上的普通谱点。

设 \(L_i=d_{F_i}(a,b)\)，则
\[
L_*=\lim_{\mathcal U}L_i.
\]
对 \(F_*\) 选择达到 (60) 的最优扩张。由引理 8 及命题 10，它为某个 \(F_{*,t}\)，\(0\le t\le1\)。

对每个 \(F_i\)，使用同一参数 \(t\) 的唯一扩张 \(F_{i,t}\)。这些扩张的逐坐标超极限是 \(F_*\) 的同尺度扩张，且满足距离条件 \(tL_*,(1-t)L_*\)。由命题 10，该超极限必为 \(F_{*,t}\)。

当 \(L_*=0\) 时，两个新增端点距离均为零，结论也由零距离搬运成立。

于是
\[
\begin{aligned}
\lim_{\mathcal U}\mathcal C_i
&\le
\lim_{\mathcal U}
\bigl(d_{F_{i,t}}(K,o)+d_{F_{i,t}}(o,V)\bigr)\\
&=
\mathcal C_*.
\end{aligned}
\tag{98}
\]

另一方面，对任意固定正整数 \(N\)，利用 (13)、(14)，有
\[
f_{n_i}^{F_i}(D)
\ge
\left\lfloor\frac{n_i}{N}\right\rfloor f_N^{F_i}(D).
\]
由于 \(T_N(D)\) 是固定有限格式、由 \(0,1\) 系数给出的张量，
\[
\lim_{\mathcal U} f_N^{F_i}(D)=f_N^{F_*}(D).
\]
所以
\[
\lim_{\mathcal U}\frac{f_{n_i}^{F_i}(D)}{n_i\ln D}
\ge\frac{f_N^{F_*}(D)}{N\ln D}.
\]
令 \(N\to\infty\)，由定理 1，
\[
\lim_{\mathcal U}\frac{f_{n_i}^{F_i}(D)}{n_i\ln D}
\ge\mathcal C_*.
\tag{99}
\]

式 (98)、(99) 与 (96) 矛盾。∎

这是非定量的一致性结论；它没有给出 \(N(D,\varepsilon)\) 的有效大小。

固定 \(D\) 的条件不能随意删去。事实上，按排列作普通和分解还有
\[
J(T_n(D))\le \ln(n!)+n\,d(K,V)\ln D.
\]
结合 (13)，可知若字母表随 \(n\) 增长且
\[
\frac{\ln D_n}{\ln n}\longrightarrow\infty,
\]
则
\[
\frac{f_n(D_n)}{n\ln D_n}\longrightarrow d(K,V).
\]
当最短绕行值严格大于 \(d(K,V)\) 时，这就不再是固定字母表下的答案。

---

## 10. 退化情形及独立交叉检查

### 10.1. 端点重合

若 \(K=V=x\)，定理 2 给出
\[
\tau_{S,D}(x,x)=2\operatorname{dist}(x,I).
\]

这也可以从受控向量容量直接交叉核验。设 \(M_x\) 采用 Chessa 第二篇 Theorem 1 中的定义。

将一个 \(r\times r\) 矩阵视作维数 \(r^2\) 的向量，得到
\[
\mathcal C_F(S;x,x)\le2M_x.
\]
反过来，对任意维数 \(r\) 的受控向量族取二次张量幂，再将维数 \(r^2\) 的向量重排为两个 \(r\) 维槽，得到
\[
\mathcal C_F(S;x,x)\ge2M_x.
\]
因此
\[
\mathcal C_F(S;x,x)=2M_x,
\]
与所附 Chessa 第二篇 Theorem 1、Proposition 7 一致。

若 \(x\in S\)，则两个槽均可由控制标签在当地准备，容量为零。

### 10.2. 一个端点在线段上

若 \(K\in I\)，取接触点 \(z=K\)，由三角不等式得到
\[
\delta_X(K,V)=d(K,V).
\]
同理，\(V\in I\) 时也成立。

事实上，只要
\[
\delta_X(K,V)=d(K,V),
\]
由 (13)、(16) 和定理 2，便能得到对每个有限 \(n\) 的精确等式
\[
J(T_n(D))
=L\ln(n!)+n\,d(K,V)\ln D.
\]

### 10.3. 零距离站点和零直径控制集

距离为零的站点之间可以由 (4) 双向无代价搬运任意有限维槽。因此形式上不同但距离为零的站点不造成额外困难。

若放宽题设，允许两个控制站点满足 \(d(a,b)=0\)，则任何自由扩张点均满足
\[
\widehat d(a,o)=\widehat d(b,o)=0.
\]
由定理 1，
\[
\tau_{S,D}(K,V)=d(K,a)+d(a,V).
\]
此时度量商中的控制线段退化为单点。

### 10.4. 字母表大小为一

若 \(D=1\)，则
\[
T_n(1)=\Delta_S(n!)
\]
补上平凡数据槽，所以分子恒为零。但归一化分母也为零，因此题设比值不定义。

### 10.5. 有限模拟的手算样本

取双控制点，并取 \(m=2\)。则
\[
c=3,\qquad q=4,\qquad
\Lambda=(\mathbb Z/4\mathbb Z)^2,\qquad M=16.
\]
有
\[
G=\{0,1,2\}^2,\qquad P=9,\qquad R=2.
\]
此时
\[
\rho(\theta_0,\theta_1)=\theta_1\bmod2,
\]
故
\[
H=(\mathbb Z/4\mathbb Z)\times\{0,2\},
\qquad |H|=8.
\]

每个差值 \(\eta-\xi\) 唯一写成
\[
h+\epsilon_i,\qquad i\in\{0,1\}.
\]
保留 \(\gamma\in G\) 后，单通道合法辅助标签对数为
\[
8\cdot2\cdot9=144.
\]

对任意两个矩阵 \(A_0,A_1\)，令
\[
B_\gamma=\gamma_0A_0+\gamma_1A_1.
\]
无绕回条件给出
\[
B_{\gamma+\epsilon_0}-B_\gamma=A_0,\qquad
B_{\gamma+\epsilon_1}-B_\gamma=A_1.
\]

插值节点为
\[
t^{\gamma_0+4\gamma_1},
\qquad (\gamma_0,\gamma_1)\in\{0,1,2\}^2.
\]
共有九个互异节点，而所需最大次数为
\[
2c(R-1)=6.
\]
因此七个矩条件可以同时实现。

因为 \(R=2\)，插值后的约束为
\[
v+w+z=3u,\qquad u,v,w,z\in\{0,1\}.
\]
作为整数等式，它只有全零和全一两种解。在这个样本中甚至不需要进一步的平方权重筛选。

特别地，特征 \(2\) 或 \(3\) 不破坏该检查，因为约束比较的是形式单项式次数，不是在基域中直接检验上述整数等式。

### 10.6. 一个已有四项下界均不足的实际谱配置

这里仅为构造例子，调用题给 Family 379《Euclidean geometry in the asymptotic spectrum of tensors》的 Theorem `thm:main` 所陈述的欧氏谱价格存在性。

其适用条件为任意基域和实 Hilbert 空间。取空间 \(\mathbb R^3\)，在其中放置
\[
a=(0,0,0),\qquad b=(3,0,0),
\]
\[
K=(1,1,0),\qquad V=(2,0,1).
\]

令 \(w>0\) 为这四点的归一化欧氏平均宽度。由该定理，对这四点的有限支撑归一化后得到一个普通谱点，其所有线距离都是欧氏距离除以 \(w\)。原定理采用二进制对数，本文的相容自然对数价格相应为原价格乘以 \((\ln2)/w\)。

两端点的投影分别是
\[
p=(1,0,0),\qquad q=(2,0,0).
\]
两端点到线段的距离均为 \(1/w\)，而
\[
d(K,V)=\frac{\sqrt3}{w}.
\]
中点为
\[
m_0=\left(\frac32,\frac12,\frac12\right),
\]
故
\[
2d(m_0,p)=2d(m_0,q)=\frac{\sqrt3}{w}.
\]

于是，题给材料中已有的四项下界的最大值为
\[
\max\left\{
d(K,V),\,
M_K+M_V,\,
2d(m_0,p),\,
2d(m_0,q)
\right\}
=\frac2w.
\]

另一方面，
\[
\begin{aligned}
\delta_X(K,V)
&=\frac1w
\min_{0\le t\le3}
\left(
\sqrt{(t-1)^2+1}
+\sqrt{(t-2)^2+1}
\right)\\
&=\frac{\sqrt5}{w}.
\end{aligned}
\]
最后一个等号由目标函数的凸性及其关于 \(t=3/2\) 的对称性得到。

因此
\[
\frac2w<\frac{\sqrt5}{w}.
\]

这四个指定点 \(p,q,K,V\) 也不可能构成 Chessa 第二篇 Theorem 2(2) 中要求的平坦梯形：该梯形的投影距离为 \(1/w\)，两个高度相同，故应有 \(d(K,V)=1/w\)，与实际的 \(\sqrt3/w\) 不符。

定理 2 给出该实际谱配置的价格
\[
\boxed{\tau_{S,D}(K,V)=\frac{\sqrt5}{w}.}
\]

这不是原命题的反例，而是对所解决范围的交叉检查：结论确实超出了相同投影和指定平坦梯形两种情形。

---

## 11. 与所附文献的对应关系及结论边界

### 11.1. 已有结论和本文证明的环节

| 环节 | 所附材料中的依据与本文处理 |
|---|---|
| 隐排列张量及绕行猜想 | G. Chessa，*The price of a hidden permutation*，2612.02196v4，Definition 4、Conjecture 21 |
| 极限存在及同端容量 | G. Chessa，*Hidden permutations and free copies in the asymptotic spectrum of tensors*，2612.04680v1，Lemma 3、Theorem 1；本文另由有限模拟及容量夹逼证明 |
| 已有共同投影、平坦梯形结论 | 同文 Theorem 2；均为本文定理 2 的特例 |
| 公共标签复制 | Family 379，Proposition `lem:submod`；本文引理 3–4 给出直接适用于原域的证明 |
| 相对排列分块 | Chessa 第二篇 Lemma 9 中的机制；本文式 (11) |
| 类型分解 | Chessa 第二篇 Lemma 10 中的相关机制；本文通过固定类型后联合标签分块使用 |
| 任意受控矩阵族的恢复 | 本文引理 6，尤其是差分分解 (26) 和错位标签转换 (28)–(36) |
| 联合预算的谱扩张 | 本文引理 7 独立证明了所需的充分必要判据，并在 (57) 中对两根线的乘积施加预算 |
| 双控制点自由集 | Chessa 第二篇 Lemma 6 已有该几何结论；本文引理 8 给出独立的三阶张量证明 |
| 谱线段的中间点刚性及价格唯一性 | 本文引理 9、命题 10 以外代数和谱扩张判据直接证明 |
| 欧氏实例的存在性 | 仅第 10.6 节调用 Family 379 的 Theorem `thm:main` |

题给 Chessa 第二篇 §2.2 还陈述了完备测地谱实现定理，引用 Zhou 的 Theorem 3.15(1) 及 Family 379 的相关谱几何结果。前者的完整原始证明未包含在所附材料中。本文按照研究问题固定给定的谱实现，并直接证明等式所需的有限谱配置性质，没有将未提供的完整扩张定理或曲率定理作为中间证明步骤。

特别地，本文不需要：

- 将任意一般谱实现嵌入欧氏平面；
- 对任意张量应用高斯切割定价公式；
- 将平均对数切秩视为普通谱点；
- 对不同张量分别选择最优谱点后，再假定它们能同时达到最优；
- 交换没有共同最优化依据的上确界与张量乘积。

### 11.2. 对更大控制集仍然保留的边界

定理 1 对任意非空控制集都证明了
\[
\tau_{S,D}(K,V)
=
\min_{\widehat F\in\mathscr E_F(S)}
\bigl(\widehat d(K,o)+\widehat d(o,V)\bigr).
\tag{100}
\]

但是，对于三个或更多控制站点的一般情形，这并不自动等于给定谱实现 \(X\) 中的
\[
\inf_{z\in H_S(X)}
\bigl(d(K,z)+d(z,V)\bigr).
\]

双控制点情形之所以能够完成这个识别，是因为：

1. 自由性等价于到两个控制端点的距离之和等于其间距离；
2. 该距离分割参数唯一确定新增站点的全部谱价格。

一般控制集未必具有这样的一维参数刻画。因此，本文不据此宣布解决 Chessa 第二篇 §7 关于较大控制集与原谱实现之间关系的第一问。

若较大控制集 \(S\) 满足
\[
W(S)=d(a,b)
\]
对其中某一对站点 \(a,b\) 成立，则仍可约化到本文的双控制点情形：所有 \(S\) 上的自由扩张点都在 \(a,b\) 的谱线段上，反向则由公共标签复制引理得到。这个特例与所附 Chessa 第二篇 Proposition 8 后的讨论一致。

### 11.3. 核验范围

本文的文献比较仅限于题给版本及节选。上述有限样本是手工计算；题给本地检查记录为 `not_run`。没有将计算样本、作者报告的 Lean 覆盖范围或未提供的形式化证明对象作为本文一般结论的证明依据。

---

## 12. 结论

对任意域上的普通归一化张量谱点，双控制点隐排列的渐近价格由原谱实现中经过控制线段的最短绕行长度精确给出：

\[
\boxed{\displaystyle
J(T_n)
=
W(\{a,b\})\ln(n!)
+
n\ln D\,
\min_{z\in[a,b]}
\bigl(d(K,z)+d(z,V)\bigr)
+o(n).
}
\]

其中 \(D\ge2\) 固定。根据定理 12，归一化后的误差甚至可以关于域、有限站点集和普通归一化谱点一致地趋于零。

证明的决定性环节是：**同一个隐排列足以渐近恢复任意受控矩阵族；而任意受控矩阵族所刻画的正是同一个自由扩张点上的两根线的联合预算。** 这使得不同最优投影之间的代价缺口可以通过张量限制与谱扩张解决，而无需任何平坦梯形假设。