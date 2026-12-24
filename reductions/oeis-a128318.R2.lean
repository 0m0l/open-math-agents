import OMAStatements.S_oeis_a128318
import Mathlib

/-!
# Reduction to a natural number recurrence and a proposed correction

H4 is the remaining asymptotic question in recurrence form. I expect it to be
false. The conditional refutation after main gives the formal implication of
the alternative limit. Here is my paper argument for that alternative limit,
pending verification. References are OEIS A128318 and Chapter VI of
Analytic Combinatorics by Flajolet and Sedgewick.

Consider the formal generating function
\[
  \sum_{n\ge0}a_n h^n=1+h\big(1+2h(1+3h(\cdots)^2)^2\big)^2.
\]
More precisely $G_y=1+yhG_{y+1}^2$ and the series on the left is $G_1$. Each coefficient depends on finitely many levels. For OEIS A128318~\cite{oeis} the conjectured limit below is one.
\begin{theorem}\label{main}
With $\rho=3/8$,
\[
       \lim_{n\to\infty}\frac{a_n\sqrt n}{n!(8/3)^n}
                  =\frac4{\sqrt{6\pi}}=0.9213177319\ldots .
\]
\end{theorem}
This draft proposes a disproof. Some numerical ratios, for orientation only, are
\[
\begin{array}{c|rrrrr}
 n&10&50&100&200&300\\ \hline
 \text{ratio}&0.56598&0.70207&0.74311&0.77699&0.79396
\end{array}
\]

\paragraph{Strategy.}
Give the root of a plane binary tree weight $y$ and increase the weight by one at each level. The ordinary coefficient of the series is denoted by $b_m(y)$. We first determine its limit when $m^{3/2}/y$ stays bounded, using a fixed number of marked vertices at a time. A Riccati equation determines the large-argument constant of this limit.

To reach $y=1$ we compare with an explicit positive function. In the recursion, cutting off a very large child subtree changes the size and the level simultaneously. The linear terms of the resulting expansion cancel after averaging over the other child. A pair of elementary multiplicative bounds then propagates the constant across all intermediate scales.

\paragraph{Relation to the exponential tower.}
The approach parallels our companion calculation for A096537. The square in this recursion changes both the limiting depth distribution and the transport equation. All calculations needed here are included.

\paragraph{Status.}
The proof is intended for independent review. It does not use a finite-data extrapolation or a uniform transfer theorem with a growing singular exponent.

Write $F(z,h)$ for the unique formal series with zero constant term satisfying
\[
                  F(z,h)=z(1+F(z+h,h))^2.
\]
Every vertex of a rooted binary tree has two distinguished child slots, either or both of which may be empty. A vertex at depth $d$ has weight $z+dh$. The root has depth zero. For real $y\ge1$ put
\[
 G_y(h)=1+F(yh,h)=\sum_{m\ge0} b_m(y)h^m
                 =1+yhG_{y+1}(h)^2.
\]
Thus $a_m=b_m(1)$. Write $T(z)=F(z,0)=z(1+T)^2$. By Lagrange inversion the unweighted counts, including the empty tree, are $c_m=\binom{2m}{m}/(m+1)$. For the uniform nonempty binary tree of order $m$ let $d_v$ be its depths and $H_m=\sum_v d_v$. Then
\begin{equation}\label{tree}
 b_m(y)=c_m y^m R_m(y),\qquad R_m(y)=\mathbb E\prod_v(1+d_v/y).
\end{equation}
Use the same identity for the empty tree, with empty product one and depth sum zero.

\begin{lemma}\label{depth}
For each fixed $a>0$, $\sup_{m\ge1}\mathbb E\exp(aH_m/m^{3/2})<\infty$.
\end{lemma}
\begin{proof}
By convexity it suffices to bound $\mathbb E\exp(a d_V/\sqrt m)$ for a uniform vertex $V$. Put $t=2z(1+T)=1-\sqrt{1-4z}$. The series for a tree with a distinguished vertex at depth $k$ is $Tt^k=2^kz^{k+1}(1+T)^{k+2}$. Indeed each ancestor has two choices of the descending slot and a free second slot. Lagrange inversion gives for $0\le k<m$
\[
 \mathbb P(d_V=k)=\frac{[z^m]Tt^k}{m c_m}
 =\frac{k+2}{2m-k}\prod_{i=0}^{k-1}\frac{2(m-1-i)}{2m-i}
 \le\frac{k+2}{m}\exp\left(-\frac{k(k+1)}{4m}\right).
\]
This gives a uniformly bounded Gaussian sum after rescaling.
\end{proof}
In particular $R_m(y)$ is bounded for bounded $\lambda=m^{3/2}/y$. The coefficient of $\lambda^j$ in this polynomial in $\lambda$ is nonnegative, bounded by $\mathbb E (H_m/m^{3/2})^j/j!$. Thus coefficientwise convergence will give convergence uniformly on each bounded interval, by bounding the tails at twice its radius.

\begin{lemma}\label{transition}
As $m\to\infty$ with $\lambda=m^{3/2}/y$ bounded,
\[
 R_m(y)=f(\sqrt2\lambda)+o(1),\qquad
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
Put $U_j(z)=[h^j]F(z,h)$, so $U_0=T$. Write $\delta=\sqrt{1-4z}=1-t$. For each fixed $j\ge1$ we claim
\begin{equation}\label{sing}
     U_j=2^{j+1}A_j\delta^{1-3j}\big(1+O(\delta)\big).
\end{equation}
Indeed, writing $\Delta=F(z+h,h)-T$, the functional equation becomes
$F=T+t\Delta+z\Delta^2$. Thus $U_1=tT'/\delta$, with $T=(1-\delta)/(1+\delta)$, and $U_1\sim4/\delta^2$. For $j\ge2$ isolate $tU_j$ on the right. The leading terms for $\delta U_j$ are
\[
             t U_{j-1}' + z \sum_{i=1}^{j-1} U_i U_{j-i}.
\]
Each derivative $\partial_z=-2\delta^{-1}\partial_\delta$ raises a pole order by at most two. A term with $l$ factors of positive total orders in $h$, and $r$ derivatives altogether in the Taylor shifts, has pole order at most $3j-l-r$. This counts $T$ in a differentiated factor as $1+(T-1)$, with the constant killed. Hence all other terms have lower order. Substitution of~\eqref{sing} gives~\eqref{ric} since $z\to1/4$.

The $U_j$ are rational in $\delta$ with possible poles only at zero and $-1$. Thus the branch in a disk slit along $[1/4,\infty)$ permits fixed-exponent singularity transfer~\cite[Chapter VI]{fs}. It gives
\[
 [z^{m-j}]U_j \sim
 \frac{4^{m-j}2^{j+1} A_j m^{(3j-3)/2}}{\Gamma((3j-1)/2)} .
\]
Divide by $c_m m^{3j/2}$ using $c_m\sim4^m/(\sqrt\pi m^{3/2})$ and apply the uniform convergence observation on page 2.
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

For real $m,y>0$ define $0<t<1$ by
\[
 \delta=1-t,\quad z=z(t)=\frac{t(2-t)}4,\quad
 S(t)=\int_t^1 \frac{z(v)}v\,\mathrm{d} v=\frac{\delta(2+\delta)}8,
 \qquad q=\frac my=\frac{S(t)}{z(t)} .
\]
Put
\[
 \alpha=\frac{tz'(t)}{z(t)}=\frac{2\delta}{1+\delta},\qquad
 \beta=(1+q\alpha)^{-1}=\frac{t(1+\delta)^2}{1+\delta+\delta^2}.
\]
Thus $\mathrm{d} q/\mathrm{d} t=-1/(t\beta)$ and the solution is unique. We have
$t\asymp y/(m+y)$ and $\delta\asymp m/(m+y)$. Write $X=m\delta^2$, $h_*=z/y$ and $D=(1+\delta)(1+\delta+\delta^2)$. Define
\begin{align*}
 \varphi(m,y)&=-m\log h_*-m-y\log t,\\
 W(m,y)&=\frac4{\sqrt\pi}\,
   \frac{\sqrt{2\pi}\,y^{y-1}\mathrm{e}^{-y}}{\Gamma(y)}
         \frac{t\delta^{3/2}}{\sqrt D}\exp\varphi(m,y).
\end{align*}
For $m,y\ge1$, Stirling and $qt\asymp\delta$ give
\begin{equation}\label{amp}
              W(m,y)\asymp\mathrm{e}^{\varphi(m,y)} m^{-3/2} X\sqrt t .
\end{equation}

\paragraph{Boundary values.}
When $X$ stays in a compact subinterval of $(0,\infty)$ and $y\to\infty$, we have $\lambda^2=X+o(1)$. Indeed $q=\delta+\delta^2/2+\delta^3+O(\delta^4)$. Also
\[
 \varphi=m\log(4y)+X/3+O(X\delta),
\]
by expanding $-\log(1-\delta^2)-1-(\log t)/q$ at $\delta=0$. Hence uniformly,
\begin{equation}\label{boundary}
 \frac{b_m(y)}{W(m,y)}
     =\frac{f(\sqrt{2X})}{4X\exp(X/3)}+o(1).
\end{equation}
The main term tends to one as $X\to\infty$ by Lemma~\ref{large}.

\paragraph{Uniform bound near the boundary.}
For each fixed $K\ge1$ and all $y$ sufficiently large depending on $K$,
\begin{equation}\label{env}
 b_m(y)\le C_0\mathrm{e}^{\varphi(m,y)}m^{-3/2}(1+X)\qquad (1\le m,\ X\le K),
\end{equation}
with an absolute $C_0$. For $1\le X\le K$ this follows from~\eqref{boundary}, and for $X<1$ from Lemma~\ref{depth} and $\varphi\ge m\log(4y)$.

For $m\ge1$ we have exactly
\[
 b_m(y)=y\sum_{j=0}^{m-1}b_j(y+1)b_{m-1-j}(y+1).
\]
Thus for $m\ge2$,
\begin{equation}\label{split}
 b_m(y)=2y\sum_{1\le s\le m/2} b_{s-1}(y+1)b_{m-s}(y+1)+E_m(y)
\end{equation}
where $E_m=0$ for even $m$ and $E_m=y b_{(m-1)/2}(y+1)^2$ for odd $m$. The variable $s$ counts the root and the smaller child subtree.

\begin{lemma}\label{tail}
Suppose inequality~\eqref{env} holds with a fixed constant for every smaller positive order at level $y+1$, irrespective of its scale parameter. For $X$ large, $E_m/W(m,y)=O(\delta/X^2)$. The same holds for the sum in~\eqref{split} over $s\delta^2>X^{1/10}$ with its prefactor, divided by $W(m,y)$, even with its second factor replaced by $W(m-s,y+1)$.
\end{lemma}
\begin{proof}
Direct differentiation gives
\[
 \ph_m=-\log h_*,\quad \ph_y=-\log t,\quad
 \ph_{mm}=\frac{\alpha\beta}{y}\asymp\frac{\delta^2}{m}.
\]
Thus $\varphi(0,y)=0$ by continuity, $\ph_m(0,y)=\log(4y)$, and for $s\le (m+1)/2$ and $m$ large,
\[
 \varphi(m,y)-\varphi(m-s,y)-\varphi(s,y)\ge c s\delta^2.
\]
Indeed integrate $\ph_m(m-s+u,y)-\ph_m(u,y)$ over $0\le u\le s$ and use the lower bound for $\ph_{mm}$ on the last $m/8$ of the inner interval. Increasing the level at order $m-s$ by one costs at most $1/t$ in the exponential, by monotonicity of $t$ in $q$. For the other subtree use
\[
 \varphi(s-1,y+1)-\varphi(s,y)\le-\log(2y).
\]
In fact along that segment the directional derivative is
$\log(h_*/t)=\log((2-t)/(4y))$ at the running parameters.

Combining~\eqref{amp} and~\eqref{env}, a summand of the normalized tail (including the middle term with $s=(m+1)/2$) is at most
\[
           C t^{-3/2} s^{-3/2}(1+s\delta^2)\exp(-c s\delta^2).
\]
Indeed $s\ge2$ in this tail, so $(s-1)^{-3/2}\le 2^{3/2}s^{-3/2}$. The root factor $2y$ cancels the cost $1/(2y)$ on the first child. The second costs $1/t$, and division by~\eqref{amp} costs another $1/\sqrt t$. The larger order is comparable to $m$ and its scale parameter is $O(X)$, while the smaller has scale at most $s\delta^2$. Thus $(m-s)^{-3/2}(1+X(m-s,y+1))=O(m^{-3/2}X)$, including at the middle term. If $t<1/2$, then $t^{-1}\le C m\le C'X$ for $y\ge1$. In all cases summing from $s\delta^2>X^{1/10}$ gives $O(\delta/X^2)$ since $\sum_{s\delta^2>U}s^{-3/2}(1+s\delta^2)\mathrm{e}^{-cs\delta^2}\le C\delta\mathrm{e}^{-cU/2}$ for $U\ge1$, by summing $s^{-3/2}$ beyond $U/\delta^2$.
\end{proof}

\paragraph{The local probabilities.}
Call $s\ge1$ local if $u=s\delta^2\le X^{1/10}$. For large $X$ these orders are below $m/2$. Set
\[
 p_s=\frac{2 c_{s-1}z^s}{t},\qquad
 A_s^*=s-1+\mathbb E H_{s-1}.
\]
This is a probability law by the tree equation. Under this law,
\begin{equation}\label{mom}
 \E_p s=\frac1\alpha,\qquad \E_p s^2=\frac{\alpha-t\alpha'}{\alpha^3},\qquad
 \E_p A_s^*=\frac{1/\alpha-1}{\delta}.
\end{equation}
The first two follow by applying $z\partial_z$ to $t$ once and twice, with $\alpha'=\mathrm{d}\alpha/\mathrm{d} t$. For the third, use $\E_p(s-1)=T/((1+T)\delta)$ and $\E_p H_{s-1}=\sum_{k\ge0}kTt^k/(1+T)$ by page 2. Stirling gives
$p_s\le C s^{-3/2}\exp(-c(s-1)\delta^2)$, since $4z=1-\delta^2$. Hence $\E_p u^j=O_j(\delta)$ for all fixed $j\ge1$. Restricting these moments to the nonlocal tail gives $O_{j,N}(\delta X^{-N})$ for any fixed $N$.

\paragraph{The comparison ratio.}
Write $L=\varphi+y\log y-y$ and $a=\log(t/y)+\tfrac32\log\delta-\tfrac12\log D$. Then $W=4\sqrt2\exp(L+a)/\Gamma(y)$. Use $\nabla_s=-s\partial_m+\partial_y$. Since $L_m=-\log h_*$ and $L_y=\log(y/t)$,
\[
 \frac{W(m-s,y+1)}{W(m,y)}
  =\frac{h_*^s}{t}\exp(B_s+\epsilon_s),\qquad
 B_s=\nabla_s a+\tfrac12\nabla_s^2 L .
\]

Write $g(t)=\log t+\tfrac32\log\delta-\tfrac12\log D$. Direct differentiation gives
\[
 y\nabla_s a=t\beta(s+q)g'(t)-1,\qquad
 y\,\mathrm{Hess}\, L=
        \begin{pmatrix}\alpha\beta&\beta\\\beta&1-q\beta\end{pmatrix}.
\]
Averaging and using $1+q\alpha=1/\beta$ gives the key identity
\begin{equation}\label{cancel}
                \E_p(B_s+A_s^*/y)=0 .
\end{equation}
Indeed, by~\eqref{mom} after multiplying by $y$ the three contributions are
\[
 \frac{t g'(t)}{\alpha}-1,\qquad
 \frac12-\frac1{2\alpha}-\frac{\beta t\alpha'}{2\alpha^2},
 \qquad \frac{1-\alpha}{\alpha\delta}.
\]
Their sum vanishes by the rational identity
\[
  g'(t)=\frac1t-\frac3{2\delta}-\frac{D'}{2D}
       =\frac{\alpha+1}{2t}+\frac{\beta\alpha'}{2\alpha}
                                      -\frac{1-\alpha}{\delta t}.
\]
This follows on inserting $\alpha'=-2/(1+\delta)^2$ and $D'/D=-1/(1+\delta)-(1+2\delta)/(1+\delta+\delta^2)$.

\paragraph{Uniform Taylor bounds.}
For local $s$ we claim
\begin{equation}\label{Taylor}
 |B_s|\le C(u+u^2)/X,\qquad
 |\epsilon_s|\le C(u^2+u^3)/X^2 .
\end{equation}
Along the whole segment the parameters $m,y,t,\delta$ are comparable with their initial values. Both $t$ and $\delta$ are smooth functions of $m/(m+y)$ up to either endpoint, with simple zeros at opposite ends by the implicit equation. Thus $t/y$ is $1/(m+y)$ times a smooth positive function there, and $\delta$ is $m/(m+y)$ times another. The first and second derivatives of $a$ are bounded by $C/m$ and $C/m^2$.

For $L$ the first diagonal entry of its Hessian is $O(\delta^2/m)$, the others $O(\delta/m)$. Indeed $\beta/t$ and $(1-q\beta)/t$ extend smoothly across both endpoints. Specifically, with $r=m/(m+y)$ each Hessian entry is $(m+y)^{-1}r^j P(r)$ with $P$ smooth, $j=1$ for the first entry and $j=0$ otherwise. Since $|\partial r|\le 1/(m+y)=r/m$, each derivative costs at most a factor $C/m$ in these bounds. Thus the cubic error from $L$ is $O((s^3\delta^2+s^2)/m^2)$. Taylor's theorem gives~\eqref{Taylor}, since $s\ge1$ and $u/X=s/m$.

\begin{lemma}\label{local}
With $K_s=2y b_{s-1}(y+1)W(m-s,y+1)/W(m,y)$, uniformly for $y\ge1$ and $X$ large,
\[
 \sum_{\rm local}K_s=1+O(\delta/X^2),\qquad
 \sum_{\rm local} K_s u\ge c\delta .
\]
\end{lemma}
\begin{proof}
Put $R_s^*=b_{s-1}(y+1)/(c_{s-1}y^{s-1})=\mathbb E\prod_v (1+(1+d_v)/y)$ for the tree of order $s-1$. Then $K_s=p_s R_s^*\exp(B_s+\epsilon_s)$. By~\eqref{Taylor} the exponential factor is
\[
 1+B_s+O((u^2+u^3+u^4)/X^2),
\]
uniformly on the local range. Since $R_s^*\ge1$ and $\E_p u=\delta^2/\alpha\asymp\delta$, the second estimate follows. For the first we show that replacing $R_s^*$ by $1+A_s^*/y$ and dropping products with $B_s$ costs $O(\delta/X^2)$ in the sum.

If $t\ge1/2$, then $s^{3/2}/y\le C u^{3/2}/X=o(1)$ on the local range. Equation~\eqref{tree}, $1+v\le\exp v$ and Lemma~\ref{depth} give
\[
 0\le R_s^*-1-A_s^*/y\le C s^3/y^2\le C u^3/X^2,\qquad
 A_s^*/y\le C u^{3/2}/X .
\]
All the indicated errors now sum as required by the moment bounds.

If $t<1/2$, then $\delta\asymp1$, $X\asymp m$ and $t/y\le C/m$. Keep the probability weight in the estimate. For $s\ge3$ we have
\[
 0\le R_s^*-1-A_s^*/y
 \le \binom{s-1}{2}(s/y)^2(1+s/y)^{s-3}.
\]
This follows by bounding each shifted depth by $s$ and marking two chosen factors. The remainder is zero for $s=1,2$. On multiplying by $p_s$ we obtain $O(m^{-2}s^4\theta^{s-3})$ for some absolute $\theta<1$ since
\[
        4z(1+s/y)\le 3/4+C s/m\le\theta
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
For each fixed positive integer $y$, as $m\to\infty$ the defining equation gives $t=2\rho y/m+O_y(m^{-2})$ and $mh_*=\rho-t/2+O(t^2)$. Consequently
\begin{equation}\label{fixed}
 W(m,y)\sim
 \frac{4(2\rho)^{1-y}/\sqrt{6\pi}}{\Gamma(y)}
                 \rho^{-m}\Gamma(m+y-1/2).
\end{equation}
In particular $2yW(m-1,y+1)\sim W(m,y)$.

Here $\exp(\varphi)\sim(m/(\mathrm{e}\rho))^m \mathrm{e}^y t^{-y}$ and $D\to6$.

For each $\eta$, fix an integer $Y$ from Lemma~\ref{bulk}. At this level the limsup of $|b_m(Y)/W(m,Y)-1|$ is at most $2\eta$. Suppose we have this conclusion at level $y+1$ and put
$v_n=\rho^{-n}\Gamma(n+y+1/2)$. In particular $b_n(y+1)=O_y(v_n)$. By log convexity
\[
             \sum_{j=1}^{n-1} v_j v_{n-j}=O_y(v_n/n),
\]
since the two ends are each $v_1v_{n-1}$, and the other terms are bounded by $v_2v_{n-2}$. The exact recurrence thus gives
\[
 b_m(y)=2y b_{m-1}(y+1)+O_y(v_{m-1}/m).
\]
Using~\eqref{fixed} propagates the same limsup bound down to $y=1$. Letting $\eta$ decrease to zero gives $b_m(1)\sim W(m,1)$.

\begin{proof}[Conclusion of Theorem~\ref{main}]
At level one we obtain
\[
 a_n=b_n(1)\sim \frac4{\sqrt{6\pi}}\rho^{-n}\Gamma(n+1/2)
      \sim\frac4{\sqrt{6\pi}}\frac{n!(8/3)^n}{\sqrt n}
\]
by Stirling's formula. Since $\pi>3$, the constant is strictly less than one.
\end{proof}

-/

namespace OMA.R_oeis_a128318_R2
open Finset Filter PowerSeries OMA.S_oeis_a128318

/-- Exact triangular recurrence of the truncated series. -/
def H1 : Prop :=
  ∀ m k r : ℕ,
    coeff (r+1) (OMA.S_oeis_a128318.trunc (m+1) k) =
      (k+1) * ∑ j ∈ range (r+1), coeff j (OMA.S_oeis_a128318.trunc m (k+1)) *
        coeff (r-j) (OMA.S_oeis_a128318.trunc m (k+1))

/-- Initial coefficients at every truncation depth. -/
def H2 : Prop :=
  ∀ m k : ℕ, coeff 0 (OMA.S_oeis_a128318.trunc m k) = 1

/-- Equivalence for a sequence whose normalized limit exists. -/
def H3 : Prop :=
  ∀ (f : ℕ → ℝ) (L : ℝ),
    Tendsto (fun n : ℕ => f n /
      ((n.factorial : ℝ) * (8/3 : ℝ)^n / Real.sqrt n)) atTop (nhds L) →
    (Asymptotics.IsEquivalent atTop f
      (fun n : ℕ => (n.factorial : ℝ) * (8/3 : ℝ)^n / Real.sqrt n) ↔ L = 1)

/-- The disputed asymptotic constant expressed solely via finite sums. -/
def H4 : Prop :=
  ∀ u : ℕ → ℕ → ℕ → ℕ,
    (∀ N y : ℕ, y ≤ N →
      u N y 0 = 1 ∧ ∀ r : ℕ, y+r+1 ≤ N →
        u N y (r+1) =
          (y+1) * ∑ j ∈ range (r+1), u N (y+1) j * u N (y+1) (r-j)) →
    Tendsto (fun n : ℕ => (u n 0 n : ℝ) /
      ((n.factorial : ℝ) * (8/3 : ℝ)^n / Real.sqrt n)) atTop (nhds 1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a128318.main := by
  intro recur base transfer claim
  let u := fun N y r : ℕ => coeff r (OMA.S_oeis_a128318.trunc (N+1-y) y)
  have recu : ∀ N y : ℕ, y ≤ N →
      u N y 0 = 1 ∧ ∀ r : ℕ, y+r+1 ≤ N →
        u N y (r+1) =
          (y+1) * ∑ j ∈ range (r+1), u N (y+1) j * u N (y+1) (r-j) := by
    intro N y hy
    refine ⟨base (N+1-y) y,?_⟩
    intro r hr
    unfold u
    rw [show N+1-y = N+1-(y+1)+1 by omega]
    exact recur _ y r
  let f := fun n : ℕ => (u n 0 n : ℝ)
  exact (transfer f 1 (claim u recu)).mpr rfl

/-- The proposed correction, if proved, rules out the original conjecture. -/
private theorem correction (recur : H1) (base : H2) (transfer : H3)
    (asymp : ∀ u : ℕ → ℕ → ℕ → ℕ,
    (∀ N y : ℕ, y ≤ N →
      u N y 0 = 1 ∧ ∀ r : ℕ, y+r+1 ≤ N →
        u N y (r+1) =
          (y+1) * ∑ j ∈ range (r+1), u N (y+1) j * u N (y+1) (r-j)) →
    Tendsto (fun n : ℕ => (u n 0 n : ℝ) /
      ((n.factorial : ℝ) * (8/3 : ℝ)^n / Real.sqrt n)) atTop
      (nhds (4 / Real.sqrt (6*Real.pi)))) :
    ¬ (type_of% @OMA.S_oeis_a128318.main) := by
  intro old
  let u := fun N y r : ℕ => coeff r (OMA.S_oeis_a128318.trunc (N+1-y) y)
  have recu : ∀ N y : ℕ, y ≤ N →
      u N y 0 = 1 ∧ ∀ r : ℕ, y+r+1 ≤ N →
        u N y (r+1) =
          (y+1) * ∑ j ∈ range (r+1), u N (y+1) j * u N (y+1) (r-j) := by
    intro N y hy
    refine ⟨base (N+1-y) y,?_⟩
    intro r hr
    unfold u
    rw [show N+1-y = N+1-(y+1)+1 by omega]
    exact recur _ y r
  let f := fun n : ℕ => (u n 0 n : ℝ)
  have eq := (transfer f _ (asymp u recu)).mp old
  have ident : 4 = Real.sqrt (6*Real.pi) := by
    simpa using (div_eq_iff (by positivity : Real.sqrt (6*Real.pi) ≠ 0)).mp eq
  have sq := congrArg (fun x : ℝ => x ^ 2) ident
  rw [Real.sq_sqrt (by positivity)] at sq
  linarith [Real.pi_gt_three]

end OMA.R_oeis_a128318_R2
