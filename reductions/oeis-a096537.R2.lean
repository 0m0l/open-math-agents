import OMAStatements.S_oeis_a096537
import Mathlib

/-!
# Reduction to a positive rational recurrence and a proposed correction

H4 is the remaining asymptotic question in recurrence form. I expect it to be
false. The conditional refutation after main gives the formal implication of
the alternative limit. Here is my paper argument for that alternative limit,
pending verification. The singularity transfer used below is from Chapter VI
of Flajolet and Sedgewick, Analytic Combinatorics. The source of the conjecture
is OEIS A096537.

The sequence A096537 of Hanna~\cite{oeis} is given by the formal exponential generating function
\[
  \sum_{n\ge0}a_n\frac{h^n}{n!}=
     \exp\big(h\exp(2h\exp(3h\exp(\cdots)))\big).
\]
Kotesovec conjectured in 2019 that the following limit is one.
\begin{theorem}\label{main}
Put $\rho=1-\mathrm{e}^{-1}$. Then
\[
 \lim_{n\to\infty}
 \frac{a_n}{2\pi n^{2n+1/2}/(\mathrm{e}^n(\mathrm{e}-1)^n)}
           = \sqrt{\frac{2}{\pi\rho}}=1.0035525153\ldots .
\]
\end{theorem}
This draft proposes a disproof. The difference in the constant is small relative to the slow convergence. The following ratios are for orientation only.
\[
\begin{array}{c|rrrrr}
 n&10&100&200&1000&3000\\ \hline
 \text{ratio}&0.83587&0.91596&0.93275&0.96105&0.97379
\end{array}
\]

\paragraph{Strategy.}
Give the root of a labelled tree weight $y$ and increase the weight by one at each level. The ordinary coefficient of the corresponding series is denoted by $b_m(y)$. We first determine its limit when $m^{3/2}/y$ stays bounded, using a fixed number of marked vertices at a time. A Riccati equation determines the large-argument constant of this limit.

To reach $y=1$ we compare with an explicit positive function. In the recursion, cutting off a very large child subtree changes the size and the level simultaneously. The linear terms of the resulting expansion cancel after averaging over the other children. A pair of elementary multiplicative bounds then propagates the constant across all intermediate scales.

\paragraph{Status.}
The proof is intended for independent review. It does not use a finite-data extrapolation or a uniform transfer theorem with a growing singular exponent.



Write $F(z,h)$ for the unique formal series with zero constant term satisfying
\[
                  F(z,h)=z\exp F(z+h,h).
\]
By the labelled rooted tree decomposition each vertex at depth $d$ has weight $z+dh$. The root has depth zero. For real $y\ge1$ put
\[
 B_y(h)=F(yh,h)=\sum_{m\ge1} b_m(y) h^m
                 =yh\exp B_{y+1}(h).
\]
The series in Theorem~\ref{main} is $\exp B_1(h)$. Work throughout with formal coefficients, so a tower of depth $n$ and exponentials truncated after degree $n$ suffice in degree $n$.

Let $T(z)=F(z,0)=z\exp T(z)$ and $c_m=[z^m]T=m^{m-1}/m!$ by Lagrange inversion. With $d_v$ the depths of a uniformly random rooted labelled tree of order $m$ and $H_m=\sum_v d_v$ we have
\begin{equation}\label{tree}
 b_m(y)=c_m y^m R_m(y),\qquad R_m(y)=\mathbb{E}\prod_v(1+d_v/y).
\end{equation}

\begin{lemma}\label{depth}
For each fixed $a>0$, $\sup_m\mathbb{E}\exp(aH_m/m^{3/2})<\infty$.
\end{lemma}
\begin{proof}
By convexity it suffices to bound $\mathbb{E}\exp(a d_V/\sqrt m)$ for a uniform vertex $V$. The series for a tree with a distinguished vertex at depth $k$ is $T^{k+1}$, by following the root-to-vertex path. Lagrange inversion gives
\[
 \mathbb P(d_V=k)=\frac{[z^m]T^{k+1}}{m c_m}
 =\frac{k+1}{m}\prod_{i=1}^{k}(1-i/m)
 \le\frac{k+1}{m}\exp\left(-\frac{k(k+1)}{2m}\right),
 \quad 0\le k<m .
\]
This gives a uniformly bounded Gaussian sum after rescaling.
\end{proof}
In particular $R_m(y)$ is bounded for bounded $\lambda=m^{3/2}/y$. The coefficient of $\lambda^j$ in this polynomial in $\lambda$ is nonnegative, bounded by $\mathbb{E} (H_m/m^{3/2})^j/j!$. Thus coefficientwise convergence will give convergence uniformly on each bounded interval, by bounding the tails at twice its radius.



\begin{lemma}\label{transition}
As $m\to\infty$ with $\lambda=m^{3/2}/y$ bounded,
\[
 R_m(y)=f(\lambda)+o(1),\qquad
 f(\lambda)=1+2\sqrt\pi\sum_{j\ge1}
      \frac{A_j(\lambda/2^{3/2})^j}{\Gamma((3j-1)/2)},
\]
uniformly on compact intervals, where
\begin{equation}\label{ric}
 A_1=1,\qquad
 A_j=(3j-4)A_{j-1}+\frac12\sum_{i=1}^{j-1}A_i A_{j-i}\quad(j\ge2).
\end{equation}
\end{lemma}
\begin{proof}
Put $U_j(z)=[h^j]F(z,h)$, so $U_0=T$. For fixed $j\ge1$, as $T\to1$,
\begin{equation}\label{sing}
 U_j=A_j\mathrm{e}^j(1-T)^{1-3j}
               \big(1+O(1-T)\big).
\end{equation}
Indeed, $F=T\exp(F(z+h,h)-T)$ and $U_1=TT'/(1-T)$. For $j\ge2$ isolate $T U_j$ on the right. The leading terms for $(1-T)U_j$ are
\[
             T U_{j-1}' + \frac T2 \sum_{i=1}^{j-1} U_i U_{j-i}.
\]
Each derivative $\partial_z=\mathrm{e}^T(1-T)^{-1}\partial_T$ raises a pole order by at most two. A term with $l$ factors of positive total orders in $h$, and with $r$ derivatives altogether in the Taylor shifts, has pole order at most $3j-l-r$. This counts $T$ in a differentiated factor as $1+(T-1)$, with the constant killed. Hence all other terms have lower order. This proves~\eqref{sing} and~\eqref{ric}.

The functions used here are meromorphic in $T$ near 1. The branch $T$ has $1-T\sim\sqrt{2(1-\mathrm{e} z)}$ by local inversion and is analytic in a dented disk at $\mathrm{e}^{-1}$. Indeed its series converges absolutely on the circle by Stirling, with $|T|<1$ elsewhere on the circle, so the inverse continues there. Fixed-exponent singularity transfer~\cite[Chapter VI]{fs} gives
\[
 [z^{m-j}]U_j \sim
 \frac{\mathrm{e}^m A_j m^{(3j-3)/2}}{2^{(3j-1)/2}\Gamma((3j-1)/2)} .
\]
Divide by $c_m m^{3j/2}$ and use page 2.
\end{proof}



\begin{lemma}\label{large}
As $\lambda\to+\infty$,
\[
                            f(\lambda)\sim 2\lambda^2\exp(\lambda^2/6).
\]
\end{lemma}
\begin{proof}
Let $A(x)=\sum_{j\ge1}A_j x^j=x+D(x)$. By~\eqref{ric},
\[
 D=3x^2D'+D^2/2+5x^2/2.
\]
Substitute $D=6x^2V'/V$, $V(0)=1$. This gives
\[
 V'=3x^2 V''+6xV'+5V/12,\qquad
 v_n=[x^n]V=\frac{3^n(1/6)_n(5/6)_n}{n!},
\]
with rising factorials. Reflection and Stirling give $v_n\sim3^n\Gamma(n)/(2\pi)$. Comparing coefficients of $DV=6x^2V'$ and using positivity gives $A_j\le6(j-1)v_{j-1}$ for $j\ge2$. The terms with a nonconstant factor from $V$ contribute at most
\[
 C3^j\sum_{i=2}^{j-1}\Gamma(i)\Gamma(j-i)=O(3^j\Gamma(j-1)).
\]
Here the sum of the reciprocal binomial coefficients in any row is bounded, by separating the two ends. Consequently
\[
                          A_j\sim 3^j\Gamma(j)/\pi .
\]

With $L=\lambda^2/3$, Stirling gives the $j$th summand of $f-1$, including its prefactor, as
\[
   (1+o_j(1))\frac{3}{\sqrt\pi}\sqrt j\,
         \exp\left(\frac j2(1+\log(L/j))\right).
\]
The error depends only on $j$. For $|j-L|\le L^{3/5}$ the exponent is
$L/2-(j-L)^2/(4L)+o(1)$ uniformly. Summation gives
$(3/\sqrt\pi)\sqrt L\cdot 2\sqrt{\pi L}\exp(L/2)$.
On $[L/2,2L]$ the second derivative is at most $-1/(4L)$, so the rest there is negligible. Past either endpoint concavity bounds the remaining terms by geometric tails times a polynomial. This proves the claimed equivalent.
\end{proof}



For real $m,y>0$ write $q=m/y$ and take $0<t<1$ determined by
\[
 q=\frac{1-\mathrm{e}^{t-1}}{t},\qquad
 \delta=1-t,\quad D=1-\delta\mathrm{e}^{-\delta},\quad
 h_*=\frac{t\mathrm{e}^{-t}}{y},\quad X=m\delta^2.
\]
The right side has derivative $-D/t^2$ and $D\ge\rho$. In particular
$t\asymp y/(m+y)$ and $\delta\asymp m/(m+y)$. Define
\begin{align*}
 \varphi(m,y)&=-m\log h_*-m-y\log t,\\
 W(m,y)&=\sqrt{2/\pi}\,
   \frac{\sqrt{2\pi}\,y^{y-1}\mathrm{e}^{-y}}{\Gamma(y)}
         \frac{t\delta^{3/2}}{\sqrt D}\exp\varphi(m,y).
\end{align*}
The exact gamma factor allows steps in $y$ without a large-level Stirling error. For $m,y\ge1$,
\begin{equation}\label{amp}
              W(m,y)\asymp\mathrm{e}^{\varphi(m,y)} m^{-3/2} X\sqrt t .
\end{equation}
This follows by Stirling and $qt=1-\mathrm{e}^{-\delta}\asymp\delta$.

\paragraph{Boundary values.}
When $X$ stays in a compact subinterval of $(0,\infty)$ and $y\to\infty$, we have $\lambda^2=X+o(1)$. Indeed $q=\delta+\delta^2/2+O(\delta^3)$. Also
\[
 \varphi=m(1+\log y)+X/6+O(X\delta),
\]
by expanding $-(1+1/q)\log t+t-2$ at $\delta=0$. Hence uniformly in this region,
\begin{equation}\label{boundary}
 \frac{b_m(y)}{W(m,y)}
     =\frac{f(\sqrt X)}{2X\exp(X/6)}+o(1).
\end{equation}
The right-hand main term tends to one as $X\to\infty$ by Lemma~\ref{large}.

\paragraph{Uniform bound near the boundary.}
For each fixed $K\ge1$ and all $y$ sufficiently large depending on $K$,
\begin{equation}\label{env}
 b_m(y)\le C_0\mathrm{e}^{\varphi(m,y)}m^{-3/2}(1+X)\qquad (X\le K),
\end{equation}
with an absolute $C_0$. For $1\le X\le K$ this follows from~\eqref{boundary}, and for $X<1$ from Lemma~\ref{depth} and $\varphi\ge m(1+\log y)$, also seen from the derivative on the next page.



The exact identity from singling out a child subtree larger than $m/2$ is
\begin{equation}\label{split}
 b_m(y)=\sum_{1\le s<m/2} b_s(y)b_{m-s}(y+1)+E_m(y),\qquad E_m(y)\ge0 .
\end{equation}
There is at most one such child and the residual rooted tree includes the original root. In the remaining trees group some children to reach total order between $m/4$ and $3m/4$ by adding children until reaching the lower endpoint. This counts every remaining tree at least once. By the product of the two forest series, for $m$ large,
\begin{equation}\label{rest}
 E_m(y)\le y^{-1}\sum_{m/4\le j\le 3m/4} b_{j+1}(y)b_{m-j}(y).
\end{equation}

\begin{lemma}\label{tail}
Suppose the inequality in~\eqref{env} holds with a fixed constant for every smaller order at levels $y,y+1$, irrespective of its scale parameter. For $X$ large, the remainder in~\eqref{rest}, divided by $W(m,y)$, is $O(\delta/X^2)$. The same holds for the sum in~\eqref{split} over $s\delta^2>X^{1/10}$, divided by $W(m,y)$, even with its second factor replaced by $W(m-s,y+1)$.
\end{lemma}
\begin{proof}
Direct differentiation gives
\[
 \ph_m=-\log h_*,\quad \ph_y=-\log t,\quad
 \ph_{mm}=\frac{\delta t}{yD}\asymp\frac{\delta^2}{m}.
\]
Thus $\varphi(0,y)=0$ by continuity, $\ph_m(0,y)=1+\log y$, and for $s\le m/2$,
\[
 \varphi(m,y)-\varphi(m-s,y)-\varphi(s,y)\ge c s\delta^2.
\]
Indeed integrate $\ph_m(m-s+u,y)-\ph_m(u,y)$ over $0\le u\le s$ and use the lower bound for $\ph_{mm}$ on the last $m/4$ of the inner interval. Increasing a large order by one multiplies its exponential factor by at most $C y/t$, while increasing its level by one costs at most $C/t$.



Combining~\eqref{amp} and~\eqref{env}, a summand of either normalized bound, with $s$ the smaller order before a possible unit increase, is at most
\[
           C t^{-3/2} s^{-3/2}(1+s\delta^2)\exp(-c s\delta^2).
\]
Here the larger order is comparable to $m$ and its scale parameter is $O(X)$, while the smaller has scale at most $s\delta^2$. If $t<1/2$, then $t^{-1}\le C m\le C'X$ for $y\ge1$. In all cases summing from $s\delta^2>X^{1/10}$ gives $O(\delta/X^2)$ by exponential decay and rescaling. This also covers the entire balanced range in~\eqref{rest}.
\end{proof}

\paragraph{The local probabilities.}
Call $s\ge1$ local if $u=s\delta^2\le X^{1/10}$. For large $X$ these orders are below $m/2$. Set
\[
 p_s=\frac{c_s(t\mathrm{e}^{-t})^s}{t},\qquad
 A_s^*=\mathbb{E} H_s .
\]
This is a probability law by the tree equation. Under this law,
\begin{equation}\label{mom}
 \E_p s=\frac1{\delta},\qquad \E_p s^2=\frac1{\delta^3},\qquad
 \E_p A_s^*=\frac{t}{\delta^2}.
\end{equation}
The first two follow by applying $z\partial_z$ to $T$ once and twice. For the third, sum the depth series $\sum_{k\ge0}kT^{k+1}$ from page 2 and divide by $t$. Stirling gives
$p_s\le C s^{-3/2}\exp(-c(s-1)\delta^2)$, since $\log t+1-t\le-\delta^2/2$. Hence $\E_p u^j=O_j(\delta)$ for all fixed $j\ge1$. Restricting these moments to the nonlocal tail gives $O_{j,N}(\delta X^{-N})$ for any fixed $N$.

\paragraph{The comparison ratio.}
Write $L=\varphi+y\log y-y$ and $a=\log(t/y)+\tfrac32\log\delta-\tfrac12\log D$. Then $W=2\exp(L+a)/\Gamma(y)$. Use $\nabla_s=-s\partial_m+\partial_y$. Since $L_m=-\log h_*$ and $L_y=\log(y/t)$,
\[
 \frac{W(m-s,y+1)}{W(m,y)}
  =\frac{h_*^s}{t}\exp(B_s+\epsilon_s),\qquad
 B_s=\nabla_s a+\tfrac12\nabla_s^2 L .
\]



The exact linear correction is
\begin{align*}
 \nabla_s a&=\frac{t^2(s+q)}{yD}
  \left(\frac1t-\frac{3}{2\delta}-\frac{t\mathrm{e}^{-\delta}}{2D}\right)-\frac1y,\\
 \tfrac12\nabla_s^2 L&=\frac{t}{2yD}
                      \left(\delta s^2-2s+\mathrm{e}^{-\delta}\right).
\end{align*}
Averaging and using $1+q\delta=D/t$ gives the key identity
\begin{equation}\label{cancel}
                \E_p(B_s+A_s^*/y)=0 .
\end{equation}
Indeed, after multiplying by $y$ the three contributions are
\[
 \frac t\delta\left(\frac1t-\frac3{2\delta}-\frac{t\mathrm{e}^{-\delta}}{2D}\right)-1,
 \qquad \frac t{2D}(\delta^{-2}-2\delta^{-1}+\mathrm{e}^{-\delta}),
 \qquad \frac t{\delta^2}.
\]
Their sum vanishes since $1-t^2=\delta(1+t)$.

\paragraph{Uniform Taylor bounds.}
For local $s$ we claim
\begin{equation}\label{Taylor}
 |B_s|\le C(u+u^2)/X,\qquad
 |\epsilon_s|\le C(u^2+u^3)/X^2 .
\end{equation}
Along the whole segment the parameters $m,y,t,\delta$ are comparable with their initial values. For $a$ the apparently singular difference $\log(t/y)$ is $\log D-\log(m+y\mathrm{e}^{-\delta})$. Both $t$ and $\delta$ are smooth functions of $m/(m+y)$ up to either endpoint, with simple zeros at opposite ends by the implicit equation. Thus $\delta$ is $m/(m+y)$ times a smooth positive function there. The function $\log D$ is smooth in that ratio since $D\ge\rho$. Its first two derivatives in $m,y$ are bounded by $C/(m+y)$ and $C/(m+y)^2$, respectively. For $a$ the bounds are $C/m$ and $C/m^2$, including the contribution of $\log\delta$.

For $L$ the entries of its Hessian are
\[
                   \frac t{yD}
        \begin{pmatrix}\delta&1\\1&\mathrm{e}^{-\delta}\end{pmatrix}.
\]
The first diagonal entry is $O(\delta^2/m)$, the others $O(\delta/m)$. Each further derivative costs at most a factor $C/m$ by the same smooth representation. Taylor's theorem gives~\eqref{Taylor}, since $s\ge1$ and $u/X=s/m$.



\begin{lemma}\label{local}
With $K_s=b_s(y)W(m-s,y+1)/W(m,y)$, uniformly for $y\ge1$ and $X$ large,
\[
 \sum_{\rm local}K_s=1+O(\delta/X^2),\qquad
 \sum_{\rm local} K_s u\ge c\delta .
\]
\end{lemma}
\begin{proof}
We have $K_s=p_s R_s(y)\exp(B_s+\epsilon_s)$. By~\eqref{Taylor} the exponential factor is
\[
 1+B_s+O((u^2+u^3+u^4)/X^2),
\]
uniformly on the local range. Since $R_s\ge1$ and $\E_p u=\delta$, the second estimate follows. For the first we show that replacing $R_s$ by $1+A_s^*/y$ and dropping products with $B_s$ costs $O(\delta/X^2)$ in the sum.

If $t\ge1/2$, then $s^{3/2}/y\le C u^{3/2}/X=o(1)$ on the local range. Equation~\eqref{tree}, $1+v\le\exp v$ and Lemma~\ref{depth} give
\[
 0\le R_s-1-A_s^*/y\le C s^3/y^2\le C u^3/X^2,\qquad
 A_s^*/y\le C u^{3/2}/X .
\]
All the indicated errors now sum as required by the moment bounds.

If $t<1/2$, then $\delta\asymp1$, $X\asymp m$ and $t/y\le C/m$. Do not approximate the light tree by a small-depth expansion without its weight. Since the root contributes one, for $s\ge3$ we have
\[
 0\le R_s-1-A_s^*/y
 \le \binom{s-1}{2}(s/y)^2(1+s/y)^{s-3}.
\]
This follows by bounding each depth by $s$ and marking two chosen factors. The remainder is zero for $s=1,2$. On multiplying by $p_s$ we obtain $O(m^{-2}s^4\theta^{s-3})$ for some absolute $\theta<1$ since
\[
        t\mathrm{e}^{1-t}(1+s/y)\le \mathrm{e}^{1/2}/2+C s/m\le\theta
\]
for local $s$ and large $X$. Likewise $p_s A_s^*/y\le C m^{-1}s^2\theta^{s-2}$ for $s\ge2$ and vanishes at one.



This proves the claimed error bounds also for small $t$. For both ranges the omitted tails of $p_s$, $p_s B_s$ and $p_s A_s^*/y$ are $O(\delta/X^2)$ by exponential decay. Indeed the bound on $B_s$ in~\eqref{Taylor} holds at the initial point for every $s$, and the displayed bounds for the weighted linear depth term hold globally. Now apply~\eqref{cancel}.
\end{proof}

\begin{lemma}\label{bulk}
For each $\eta>0$ there exist $K,Y$ such that
\[
       \left|\frac{b_m(y)}{W(m,y)}-1\right|\le 2\eta
       \qquad(y\ge Y,\ X\ge K).
\]
\end{lemma}
\begin{proof}
Assume $0<\eta<1/4$. For local $s$ write $X_s=X(m-s,y+1)$. There is an absolute $c_0\in(0,1)$ with $X_s\ge c_0 X$ by comparability on the Taylor segment. Also $X_s\le(m-s)\delta^2$ since $q$ decreases. Hence
\[
 \sum_{\rm local}K_s(1/X_s-1/X)\ge X^{-2}\sum_{\rm local}K_s u
                              \ge c\delta/X^2 .
\]
Take $K$ large and then $Y$ large. On $c_0K\le X\le K$ we have $|b_m/W-1|\le\eta$ by~\eqref{boundary}. Define
\[
                g(X)=\eta+M\big((c_0K)^{-1}-X^{-1}\big)
                      \qquad(X\ge c_0K).
\]
Here $M$ is an absolute constant chosen below, and $K$ is taken large enough that $g\le2\eta$.

Induct on $m$, simultaneously for all $y\ge Y$, to prove $|b_m/W-1|\le g(X)$ for $X\ge c_0K$. In the step $X>K$, the induction bounds and~\eqref{amp} give~\eqref{env} for all smaller orders with $X>K$, and the boundary estimate~\eqref{env} handles the rest. The common constant is absolute and independent of $K,M,\eta$. Lemma~\ref{tail} therefore applies.



Divide~\eqref{split} by $W$ and apply the induction bounds at local orders. For the upper estimate,
\[
 \frac{b_m(y)}{W(m,y)}
 \le (1+g(X))\sum_{\rm local}K_s
             -M c\delta/X^2+C_1\delta/X^2 .
\]
For the lower estimate omit all nonlocal and remainder terms, obtaining
$(1-g(X))\sum_{\rm local}K_s+Mc\delta/X^2$ as a lower bound. By Lemma~\ref{local}, a sufficiently large absolute $M$ proves both inequalities. This closes the induction.
\end{proof}

\paragraph{Finite descent.}
For each fixed positive integer $y$, as $m\to\infty$ the defining equation gives $t=\rho y/m+O_y(m^{-2})$ and $mh_*=\rho-t+O(t^2)$. Consequently
\begin{equation}\label{fixed}
 W(m,y)\sim
 \frac{\sqrt{2/\pi}\,\rho^{1/2-y}}{\Gamma(y)}
                 \rho^{-m}\Gamma(m+y-1/2).
\end{equation}
In particular $yW(m-1,y+1)\sim W(m,y)$.

We recall the elementary coefficient estimate used to descend. If $B$ has zero constant term and its coefficients $b_n$ are nonnegative and $O(v_n)$ with
$v_n=\rho^{-n}\Gamma(n+\alpha)$, $n\ge1$, for a fixed $\alpha>0$, then
\[
                  [h^n]\exp B=b_n+O(v_n/n).
\]
Indeed $\sum_{j=1}^{n-1} v_j v_{n-j}=O(v_n/n)$, by treating the two ends separately and bounding each other term by $v_2v_{n-2}$ by log convexity. Writing $d_n=[h^n]\exp B$, differentiation gives
\[d_n=b_n+\sum_{1\le j<n}(j/n)b_jd_{n-j}.\] Induct first to get $d_n\le C v_n$: start beyond the index where the convolution factor with the bound on $b_j$ is at most $1/2$, and enlarge $C$ for the initial terms. Substitution gives the stated error.

For each $\eta$, fix an integer $Y$ from Lemma~\ref{bulk}. At this level the limsup of $|b_m(Y)/W(m,Y)-1|$ is at most $2\eta$. The estimate applied to $B_{y+1}$, the identity $B_y=yh\exp B_{y+1}$ and~\eqref{fixed} propagate the same bound down to $y=1$. Letting $\eta$ decrease to zero gives $b_m(1)\sim W(m,1)$.



\begin{proof}[Conclusion of Theorem~\ref{main}]
The same exponential coefficient estimate at $y=1$ gives
\[
 \frac{a_n}{n!}=[h^n]\exp B_1(h)
     \sim \sqrt{\frac{2}{\pi\rho}}\,\rho^{-n}\Gamma(n+1/2)
     \sim \frac{2}{\sqrt\rho}\left(\frac{n}{\mathrm{e}-1}\right)^n .
\]
Multiply by Stirling's equivalent for $n!$. Finally $\pi\rho<2$, for example by $\pi<22/7$ and $\mathrm{e}<11/4$. Thus the limit differs from one.
\end{proof}
-/

namespace OMA.R_oeis_a096537_R2
open Finset Filter Polynomial OMA.S_oeis_a096537

/-- Differentiate a truncated exponential at all orders below its cutoff. -/
def H1 : Prop :=
  ∀ N y r : ℕ, r < N → ∀ p : Polynomial ℚ,
    let q := expTrunc N (((y+1 : ℚ) • X) * p)
    (r+1 : ℚ) * q.coeff (r+1) =
      (y+1 : ℚ) * (∑ j ∈ range (r+1), (j+1 : ℚ) * p.coeff j * q.coeff (r-j))

/-- Constant terms at all depths and starting levels. -/
def H2 : Prop :=
  ∀ N m k : ℕ, (tower N m k).coeff 0 = 1

/-- Transfer an arbitrary leading constant through Stirling's formula. -/
def H3 : Prop :=
  ∀ (f : ℕ → ℝ) (L : ℝ),
    Tendsto (fun n : ℕ => f n / ((n : ℝ) / (Real.exp 1 - 1)) ^ n) atTop (nhds L) →
    Tendsto (fun n : ℕ => (n.factorial : ℝ) * f n /
      (2 * Real.pi * (n : ℝ) ^ (2 * (n : ℝ) + 1 / 2) /
        (Real.exp (n : ℝ) * (Real.exp 1 - 1) ^ n))) atTop (nhds (L / Real.sqrt (2*Real.pi)))

/-- The disputed leading constant for the triangular recurrence. -/
def H4 : Prop :=
  ∀ u : ℕ → ℕ → ℕ → ℚ,
    (∀ N y : ℕ, y ≤ N →
      u N y 0 = 1 ∧ ∀ r : ℕ, y+r+1 ≤ N →
        (r+1 : ℚ) * u N y (r+1) =
          (y+1 : ℚ) * ∑ j ∈ range (r+1), (j+1 : ℚ) * u N (y+1) j * u N y (r-j)) →
    Tendsto (fun n : ℕ => (u n 0 n : ℝ) / ((n : ℝ) / (Real.exp 1 - 1)) ^ n) atTop (nhds (Real.sqrt (2*Real.pi)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a096537.main := by
  intro recur base transfer claim
  let u := fun N y r : ℕ => (tower N (N-y) (y+1)).coeff r
  have recu : ∀ N y : ℕ, y ≤ N →
      u N y 0 = 1 ∧ ∀ r : ℕ, y+r+1 ≤ N →
        (r+1 : ℚ) * u N y (r+1) =
          (y+1 : ℚ) * ∑ j ∈ range (r+1), (j+1 : ℚ) * u N (y+1) j * u N y (r-j) := by
    intro N y hy
    refine ⟨base N (N-y) (y+1),?_⟩
    intro r hr
    let p := tower N (N-(y+1)) (y+2)
    have step := recur N y r (by omega) p
    have eq : tower N (N-y) (y+1) = expTrunc N (((y+1 : ℚ) • X) * p) := by
      conv_lhs => arg 2; rw [show N-y = N-(y+1)+1 by omega]
      rw [tower]
      push_cast
      rfl
    unfold u
    rw [eq]
    exact step
  let f := fun n : ℕ => (u n 0 n : ℝ)
  have heq : (fun n : ℕ => (n.factorial : ℝ) * f n /
      (2 * Real.pi * (n : ℝ) ^ (2 * (n : ℝ) + 1 / 2) /
        (Real.exp (n : ℝ) * (Real.exp 1 - 1) ^ n))) =
      (fun n : ℕ => (a n : ℝ) /
      (2 * Real.pi * (n : ℝ) ^ (2 * (n : ℝ) + 1 / 2) /
        (Real.exp (n : ℝ) * (Real.exp 1 - 1) ^ n))) := by
    funext n
    simp [f,u,a]
  have ans := transfer f _ (claim u recu)
  rw [heq,div_self (by positivity)] at ans
  exact ans

/-- The proposed replacement for H4 would instead refute the catalogue conjecture. -/
private theorem correction (recur : H1) (base : H2) (transfer : H3)
    (asymp : ∀ u : ℕ → ℕ → ℕ → ℚ,
    (∀ N y : ℕ, y ≤ N →
      u N y 0 = 1 ∧ ∀ r : ℕ, y+r+1 ≤ N →
        (r+1 : ℚ) * u N y (r+1) =
          (y+1 : ℚ) * ∑ j ∈ range (r+1), (j+1 : ℚ) * u N (y+1) j * u N y (r-j)) →
    Tendsto (fun n : ℕ => (u n 0 n : ℝ) / ((n : ℝ) / (Real.exp 1 - 1)) ^ n) atTop
      (nhds (2 / Real.sqrt (1 - 1 / Real.exp 1)))) :
    ¬ (type_of% @OMA.S_oeis_a096537.main) := by
  intro old
  let u := fun N y r : ℕ => (tower N (N-y) (y+1)).coeff r
  have recu : ∀ N y : ℕ, y ≤ N →
      u N y 0 = 1 ∧ ∀ r : ℕ, y+r+1 ≤ N →
        (r+1 : ℚ) * u N y (r+1) =
          (y+1 : ℚ) * ∑ j ∈ range (r+1), (j+1 : ℚ) * u N (y+1) j * u N y (r-j) := by
    intro N y hy
    refine ⟨base N (N-y) (y+1),?_⟩
    intro r hr
    let p := tower N (N-(y+1)) (y+2)
    have step := recur N y r (by omega) p
    have eq : tower N (N-y) (y+1) = expTrunc N (((y+1 : ℚ) • X) * p) := by
      conv_lhs => arg 2; rw [show N-y = N-(y+1)+1 by omega]
      rw [tower]
      push_cast
      rfl
    unfold u
    rw [eq]
    exact step
  let f := fun n : ℕ => (u n 0 n : ℝ)
  have heq : (fun n : ℕ => (n.factorial : ℝ) * f n /
      (2 * Real.pi * (n : ℝ) ^ (2 * (n : ℝ) + 1 / 2) /
        (Real.exp (n : ℝ) * (Real.exp 1 - 1) ^ n))) =
      (fun n : ℕ => (a n : ℝ) /
      (2 * Real.pi * (n : ℝ) ^ (2 * (n : ℝ) + 1 / 2) /
        (Real.exp (n : ℝ) * (Real.exp 1 - 1) ^ n))) := by
    funext n
    simp [f,u,a]
  have ans := transfer f _ (asymp u recu)
  rw [heq] at ans
  have eq := tendsto_nhds_unique ans old
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hr : 0 < 1 - 1 / Real.exp 1 := sub_pos.mpr ((div_lt_one (by positivity)).mpr he)
  have hi : 1 - 1 / Real.exp 1 < 7/11 := by
    have := Real.exp_one_lt_d9
    have h : (4 : ℝ)/11 < 1 / Real.exp 1 := (lt_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hp : Real.pi < 22/7 := by linarith [Real.pi_lt_d4]
  have ident : 2 = Real.sqrt (2*Real.pi) * Real.sqrt (1 - 1 / Real.exp 1) := by
    apply (div_eq_iff (by positivity : Real.sqrt (1 - 1 / Real.exp 1) ≠ 0)).mp
    exact div_eq_iff (by positivity) |>.mp eq |>.trans (one_mul _)
  have sq := congrArg (fun x : ℝ => x ^ 2) ident
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hr.le] at sq
  nlinarith [mul_lt_mul_of_pos_right hp hr]

end OMA.R_oeis_a096537_R2
