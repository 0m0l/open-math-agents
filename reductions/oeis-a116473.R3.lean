import OMAStatements.S_oeis_a116473
import Mathlib

/-!
# Width variance and a quantitative almost-everywhere result

H4 below is the remaining all-integers problem. The following paper proof
establishes its witnesses with a quantitative exceptional set. The analytic
estimates await independent review and are not formalized.

Let $a(n)$ count Young diagrams that contain exactly $n$ subdiagrams, including the empty diagram and the diagram itself. Franklin T. Adams-Watters conjectured in 2006 that $a(n)\to\infty$ (OEIS A116473~\cite{oeis}). We obtain a result outside a sparse exceptional set, uniformly in the location of the interval. All logarithms are natural.
\begin{theorem}\label{main}
Fix $0<\alpha<1$ and
\[
                   0<c<\frac{(1-\alpha)^2}{2\log 2}.
\]
For every sufficiently large integer $X$ and every interval $I$ of $X$ consecutive integers with $\min I\ge X$,
\[
 \#\left\{n\in I:a(n)<\exp\big(c(\log\log X)^2\big)\right\}
                 \le X\exp\big(-(\log X)^\alpha\big).
\]
\end{theorem}
In particular, even restricting to $[X,2X)$ the lower bound outgrows every power of $\log X$. For shorter intervals the parameter is their length. The argument does not resolve the conjecture for every integer.

\paragraph{Strategy.}
A fixed diagram with $h$ subdiagrams gives an arithmetic progression of possible counts upon adding a row. After adding two rows, the original width variance controls the residue of the last count. We exploit this identity twice. First it bounds collisions when building many different diagrams. Later it bounds correlations between the corresponding progressions.

To get the stated exceptional set we partition a selection of the moduli into families with disjoint prime supports. Centered second moments then multiply for a uniform random residue. A direct count transfers the product estimate to any interval of the required length.

\paragraph{Context.}
The width profile and residue-cover approaches to this problem in the Open Math Agents project, including work by \texttt{@IbnouT} and \texttt{@mariebks}~\cite{prior}, motivated the use of first-row extensions. The variance calculation and the quantitative estimates below are given in full. This draft awaits independent review.

For a nonempty diagram $\lambda$, let $j(\nu)$ denote the width of $\nu$, with the empty width set to zero. Write
\[
 h=\sum_{\nu\subseteq\lambda}1,\quad
 S=\sum_{\nu\subseteq\lambda} j(\nu),\quad
 T=\sum_{\nu\subseteq\lambda} j(\nu)^2,\quad
 E=hT-S^2 .
\]
Thus $E$ is $h^2$ times the variance of the width under the uniform law. We have $0<E<h^4$, since both widths zero and one occur and the width is at most $h-1$ by counting single rows.

\begin{lemma}\label{row}
Prepend a row of length $w\ge j(\lambda)$ and use primes for the statistics of the new diagram. Then
\begin{align}
 m:=h'&=h(w+1)-S, \label{mass}\\
 2S'&=hw(w+1)-T+S, \label{first}\\
 2h S'+E&=m(m+2S-h). \label{variance}
\end{align}
\end{lemma}
\begin{proof}
A subdiagram is a choice of $\nu\subseteq\lambda$ and a first row of any length from $j(\nu)$ to $w$, allowing the empty first row only for the empty diagram. Counting choices and summing these lengths gives the first two formulas. Substitution gives the third.
\end{proof}
Call the diagram admissible when $(h,S)=1$, so $(h,E)=1$ as well. If $m\equiv-S\pmod h$ and $m\ge h^2$, the width $w=(m+S)/h-1$ is integral and large enough. If also $(m,2E)=1$, the child is admissible by~\eqref{variance}.

\paragraph{One further row.}
For odd $m$ and an admissible parent, $(2h,m)=1$. Adding a second row at the top yields the prescribed count $n$ precisely when
\begin{equation}\label{event}
       2hn\equiv E\pmod m,\qquad (n+S')/m-1\ge w.
\end{equation}
Indeed, by~\eqref{variance} the congruence is $n\equiv-S'\pmod m$. This explains the importance of the reduced fraction $E/h$ in distinguishing residue conditions.

Fix $r>2$ and $\epsilon=(r-2)/2$. Choose a sufficiently large $H_0$ and set $H_i=H_0^{r^i}$. At stage $i$ we keep a family of admissible diagrams with $h\le H_i$, all pairs $(h,E)$ distinct. Its weight is $A_i=\sum 1/h$, summed over diagrams with multiplicities in $h$. Start with $(2,1)$, having $(h,S,T,E)=(5,6,10,14)$.

At a step with $H=H_i$, generate, for each parent, all children of page 2 with
\[
       H^{2+\epsilon}\le m\le H^r,\quad m\equiv-S\pmod h,
                     \qquad (m,2E)=1 .
\]
They are distinct diagrams since stripping the first row recovers the parent. Keep one child for each distinct pair $(m,E')$.

\paragraph{Weight before discarding duplicates.}
In any complete dyadic interval $[U,2U)$ in the range, inclusion-exclusion gives the count per parent as
\[
       \frac Uh\prod_{p\mid 2E,\ p\nmid h}(1-1/p)+O(\tau(2E)).
\]
Indeed primes dividing $h$ are already excluded. We use the elementary divisor bound $\tau(N)=N^{o(1)}$ and Mertens' product estimate $\prod_{p\le t}(1-1/p)\asymp 1/\log t$~\cite{mertens}. The product above is $\gg 1/\log\log H$ by taking primes through $(\log H)^2$ and observing that $O(\log H)$ larger prime divisors contribute a factor $1-o(1)$. Since $2E\le 2H^4$, the error is $H^{o(1)}$. There are $\gg_r\log H$ complete intervals, so the new weight before discarding is at least
\[
                b_r A_i\log H/\log\log H
\]
for a constant $b_r>0$. It is at most $C_r A_i\log H$ by counting the progression alone, including any incomplete intervals. Iterating this upper estimate yields
\[
                  A_i\le \exp\big(O_r((\log\log H_i)^2)\big)=H_i^{o(1)} .
\]
The bound is uniform for sufficiently large starting scale, since $i=O_r(\log\log H_i)$.

\paragraph{Weight lost.}
If two different parents with data $(h,E)$ and $(g,F)$ lead to the same pair $(m,E')$, then
\[
                   m\mid E^2g^2-F^2h^2 .
\]
In fact $E'\equiv-(S')^2\bmod m$, so~\eqref{variance} gives $4h^2 E'\equiv-E^2\bmod m$ and likewise with $g,F$. The displayed integer is nonzero since the positive fractions $E/h$ and $F/g$ are distinct and reduced. Its size is at most $2H^{10}$, so for each pair of parents there are $H^{o(1)}$ possible common masses $m$. A single parent produces at most one child per $m$. There are at most $HA_i$ parents. Counting all colliding pairs bounds the discarded weight by
\[
        (HA_i)^2 H^{-2-\epsilon+o(1)}=o(A_i).
\]
Thus $A_{i+1}\ge (b_r/2)A_i\log H_i/\log\log H_i$ from the start by increasing $H_0$.

\paragraph{Choice of scales.}
Fix $\alpha,c$ as in Theorem~\ref{main}. Choose $r>2$ sufficiently close to two that $c<(1-\alpha)^2/(2\log r)$. Put
\[
 k=\lfloor(\log X)^\alpha\rfloor,\quad M=X^{1/(10k)},\quad
 L=\log\log M,\qquad Z=M^{1/L^2}.
\]
Let $i$ be maximal with $H_i\le M^{1/10}$. For these terminal parents,
\[
 M^\eta\le h\le M^{1/10},\qquad \eta=(2+\epsilon)/(10r^2),
\]
since $H_{i+1}>M^{1/10}$ and $h\ge H_{i-1}^{2+\epsilon}$. Write $A=A_i$. We have $i=L/\log r+O_r(1)$ for fixed $H_0$. Taking logs in the weight estimate gives
\begin{align}
  \log A&\ge\sum_{j<i}\log\log H_j-O_r(L\log L)\notag\\
        &\ge\frac{L^2}{2\log r}-O_r(L\log L). \label{abund}
\end{align}
Here $\log\log H_j=\log\log H_0+j\log r$ and $L=(1-\alpha)\log\log X+O(1)$. The slack in the choice of $r$ will absorb losses of order $L\log L$ in logarithms.

For each terminal parent consider the integers
\[
  M\le m\le2M,\qquad m\equiv-S\bmod h,\qquad
                   p\mid m\ \Longrightarrow\ p>Z
\]
where $p$ denotes a prime. We no longer require $(m,E)=1$. For each such choice define an event on integers
\[
                    \mathcal E_{\lambda,m}:\quad 2hn\equiv E\pmod m .
\]
This is one residue class modulo $m$. For every $n\in I$, each event that occurs gives a distinct diagram counted by $a(n)$. Indeed $m\ge h^2$ and $n\ge X\ge m^2$, so both row lengths are valid by page 2. Stripping the two new rows recovers the parent and stripping just the last recovers the diagram of mass $m$.

\begin{lemma}\label{sieve}
For every parent there are $\gg M/(h\log Z)$ such moduli with at most $C\log L$ distinct prime factors, for an absolute $C$.
\end{lemma}
\begin{proof}
Let $b=1$ or $b=p$ for $Z<p\le\sqrt M$ and $p\nmid h$. The number of the displayed moduli divisible by $b$ is uniformly
\[
 (1+o(1))\frac M{hb}V_h,\qquad
 V_h=\prod_{\substack{\ell\le Z\\\ell\nmid h}}(1-1/\ell)\gg 1/\log Z
\]
with $\ell$ prime. Indeed apply the two Bonferroni bounds to the excluded primes with successive cutoffs near $C_1L$. Each term counts a progression with error at most two, and there are at most $(1+Z)^{C_1L+2}=M^{o(1)}$ terms. The absolute tail in the main-term factor is bounded by
\[
          \sum_{j\ge C_1L-1}\frac{(\sum_{\ell\le Z}1/\ell)^j}{j!}
               \ll \mathrm{e}^{-3L}=o(V_h)
\]
for a sufficiently large $C_1$ by Mertens' estimate. The rounding error is negligible since $M/(hb)\ge M^{2/5}$.

Dividing the counts for $b=p$ by the count for $b=1$ and summing gives mean at most $O(\log L)$ primes through $\sqrt M$, since $\sum_{Z<p\le\sqrt M}1/p=2\log L+O(1)$. There are at most two larger primes per modulus. Markov's inequality proves the claim.
\end{proof}

Retain only the moduli with at most $C\log L$ prime factors as in Lemma~\ref{sieve}. Color every prime through $2M$ independently and uniformly with one of $k$ colors. Assign a modulus to color $j$ if every prime dividing it has color $j$. Discard the rest. We use a single coloring for all parents.

\begin{lemma}\label{color}
There is a coloring such that for every $j$ the total weight of assigned events satisfies
\[
    \mu_j:=\sum_{\lambda,m\,:\,\text{color }j}\frac1m
                            \ge A\exp(-O_\alpha(L\log L)).
\]
\end{lemma}
\begin{proof}
Fix a parent and color, and let $Y$ count the assigned moduli for this pair. Write $q=k^{-C\log L}$. By the lemma,
\[
                     \mathbb E Y\gg q M/(h\log Z).
\]
Coprime moduli have independent assignments. Bound the variance by the number of ordered pairs sharing a prime, including the diagonal. Every such prime $p>Z$ is coprime to $h$, so
\[
 \operatorname{Var}Y\le
 \sum_{Z<p\le 2M,\,p\nmid h}\left(\frac M{hp}+1\right)^2
                  \ll\frac{M^2}{h^2 Z}+M .
\]
Here we used $(t+1)^2\le2(t^2+1)$ and summed the inverse squares over integers above $Z$. Thus the probability of falling below half the mean is at most
\[
 O\left(q^{-2}(\log Z)^2(1/Z+h^2/M)\right)=o(1/k).
\]
Indeed $\log k=O_\alpha(L)$, $h\le M^{1/10}$ and $\log Z=\exp(L)/L^2$.

For each color sum the weights $1/h$ of parents failing its test. The expected sum of these bad weights over all colors is $o(A)$. Hence a coloring exists with total bad weight at most $A/2$. For this coloring, each color has successful parents of weight at least $A/2$. Each successful parent contributes $\gg q/(h\log Z)$ to $\mu_j$ by $m\le2M$. This gives the bound.
\end{proof}
In particular~\eqref{abund} gives $\log\mu_j\ge L^2/(2\log r)-O_{\alpha,r}(L\log L)$ simultaneously.

Fix this coloring. Work first with a uniform random residue modulo the least common multiple of the retained moduli. Let $Y_j(n)$ count occurring events of color $j$, of mean $\mu_j$. The $Y_j$ are independent by the Chinese remainder theorem.

Within one color two events with moduli $m,m'$ are independent if $d=(m,m')=1$. Otherwise their joint probability is zero unless the prescribed residues agree modulo $d$, and is then $d/(mm')$. The diagonal contributes at most $\mu_j$ to the variance.

\paragraph{Different parents.}
Compatibility for parents with data $(h,E)$ and $(g,F)$ requires
\[
                     d\mid \Delta=Eg-Fh.
\]
We have $0<|\Delta|\le 2M^{1/2}$ by distinctness of the reduced fractions and the bounds on $h,g$. A possible $d$ is coprime to $hg$. For fixed $d$ at most $M/(hd)+1\ll M/(hd)$ moduli from the first parent are divisible by $d$ since $hd\le2M^{3/5}$, and similarly for the second parent. Their total contribution for this parent pair is at most
\[
 \frac{C_2}{hg}
   \sum_{\substack{d\mid\Delta,\ d>1\\p\mid d\Rightarrow p>Z}}\frac1d
 \ll \frac{\log M}{hgZ} .
\]
Indeed the divisor sum is at most $\prod_{p\mid\Delta,\,p>Z}(1-1/p)^{-1}-1$, with $O(\log M)$ factors.

\paragraph{Same parent.}
For distinct moduli $d\le M/h$, since $m/d$ and $m'/d$ are congruent modulo $h$ by $(d,h)=1$ and lie in an interval of length $M/d$. Summing the same estimate $O(1/(h^2d))$ through $M/h$ gives $O(\log M/h^2)$ per parent. Consequently
\[
 \operatorname{Var}Y_j
 \le \mu_j+O\left(\frac{A^2\log M}{Z}+\frac{A\log M}{M^\eta}\right).
\]
Using Lemma~\ref{color} and~\eqref{abund} we obtain, for some fixed $\gamma>0$,
\begin{equation}\label{var}
                    \operatorname{Var}Y_j/\mu_j^2\le\exp(-\gamma L^2).
\end{equation}

\begin{proof}[Conclusion of Theorem~\ref{main}]
Use the nonnegative function
\[
              P(n)=\prod_{j=1}^k \left(Y_j(n)/\mu_j-1\right)^2 .
\]
In the uniform residue model~\eqref{var} and independence give $\mathbb E P\le\exp(-\gamma kL^2)$. Expand $P$ as a linear combination of products of event indicators. Each product prescribes either one residue class modulo the least common multiple of the moduli involved or the empty set. Thus the mean of each product on $I$ differs from its model mean by at most $1/X$.

The number of events of color $j$ is at most $2M\mu_j$. Hence before collecting terms the sum of absolute coefficients is at most $(2M+1)^{2k}$. This proves
\[
             \frac1X\sum_{n\in I}P(n)
          \le \exp(-\gamma kL^2)+(2M+1)^{2k}/X
          \le \exp(-\gamma kL^2)+X^{-7/10}
\]
for large $X$, using $M^{2k}=X^{1/5}$ and $k=o(\log X)$.

By the choice of $r$ and the estimate on page 6, the threshold $\exp(c(\log\log X)^2)$ is below $\mu_j/2$ for every $j$ once $X$ is large. Since $a(n)\ge Y_j(n)$ on $I$, any exception has $P(n)\ge4^{-k}$. The exceptional proportion is therefore at most
\[
          4^k\left(\exp(-\gamma kL^2)+X^{-7/10}\right)
                 \le \exp(-(\log X)^\alpha).
\]
\end{proof}

References are OEIS A116473, the project desk and PR 259559 (R2),
and the classical divisor and Mertens estimates in Hardy and Wright.
-/

namespace OMA.R_oeis_a116473_R3
open OMA.S_oeis_a116473 YoungDiagram Filter Finset

-- Finiteness lemmas from @minimumnz, A116473.R1.
private theorem down_finite (μ : YoungDiagram) : {ν : YoungDiagram | ν ≤ μ}.Finite := by
  apply Set.Finite.of_injOn (f := YoungDiagram.cells) (t := (μ.cells.powerset : Set _))
  · intro ν hν
    exact Finset.mem_powerset.mpr (YoungDiagram.cells_subset_iff.mpr hν)
  · intro ν _ ξ _ h
    exact YoungDiagram.ext h
  · exact Finset.finite_toSet _

private theorem row_bound (μ : YoungDiagram) : μ.rowLen 0 ≤ numSub μ := by
  classical
  let row (k : ℕ) := YoungDiagram.ofRowLens [k] (by simp [List.sortedGE_iff_pairwise])
  have hr (k : ℕ) (i j : ℕ) : (i,j) ∈ row k ↔ i=0 ∧ j<k := by
    simp only [row,YoungDiagram.mem_ofRowLens,List.length_singleton]
    constructor
    · rintro ⟨h,hj⟩
      have : i=0 := by omega
      subst i
      exact ⟨rfl,by simpa using hj⟩
    · rintro ⟨rfl,hj⟩
      exact ⟨by decide,hj⟩
  have inj : Function.Injective row := by
    intro i j hh
    have h (m : ℕ) : m < i ↔ m < j := by
      have := SetLike.ext_iff.mp hh (0,m)
      simpa only [hr,true_and] using this
    exact le_antisymm (Nat.le_of_not_gt fun h' => (Nat.lt_irrefl _) ((h j).mp h'))
      (Nat.le_of_not_gt fun h' => (Nat.lt_irrefl _) ((h i).mpr h'))
  have h := Set.ncard_le_ncard_of_injOn (s := (Finset.range (μ.rowLen 0) : Set ℕ))
    (t := {ν : YoungDiagram | ν ≤ μ}) row (by
      intro k hk p hp
      obtain ⟨i,j⟩ := p
      obtain ⟨rfl,hj⟩ := (hr k i j).mp hp
      exact YoungDiagram.mem_iff_lt_rowLen.mpr (hj.trans (Finset.mem_range.mp hk)))
    inj.injOn (down_finite μ)
  simpa [numSub] using h

private theorem sub_transpose (μ : YoungDiagram) : numSub μ.transpose = numSub μ := by
  unfold numSub
  apply Set.ncard_congr (fun ν _ => ν.transpose)
  · intro ν h
    change ν.transpose ≤ μ
    simpa only [YoungDiagram.transpose_transpose] using YoungDiagram.transpose_mono h
  · intro ν ξ _ _ he
    exact YoungDiagram.transpose_eq_iff.mp he
  · intro ξ h
    exact ⟨ξ.transpose,YoungDiagram.transpose_mono h,YoungDiagram.transpose_transpose ξ⟩

private theorem fiber_finite (n : ℕ) : {μ : YoungDiagram | numSub μ = n}.Finite := by
  apply Set.Finite.of_injOn (f := YoungDiagram.cells)
    (t := (((Finset.range n ×ˢ Finset.range n).powerset) : Set _))
  · intro μ hμ
    change numSub μ=n at hμ
    apply Finset.mem_powerset.mpr
    rintro ⟨i,j⟩ hcell
    have h := row_bound μ
    have h' := row_bound μ.transpose
    rw [sub_transpose,YoungDiagram.rowLen_transpose,hμ] at h'
    have hx := YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem (le_refl i) (Nat.zero_le j) hcell)
    have hy := YoungDiagram.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le i) (le_refl j) hcell)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hx.trans_le h'),
      Finset.mem_range.mpr (hy.trans_le (h.trans_eq hμ))⟩
  · intro _ _ _ _ h
    exact YoungDiagram.ext h
  · exact Finset.finite_toSet _

/-- A new row extends the width distribution by finite intervals. -/
def H1 : Prop :=
  ∀ (μ : YoungDiagram) (F : Finset YoungDiagram) (w : ℕ),
    (∀ ν, ν ∈ F ↔ ν ≤ μ) → μ.rowLen 0 ≤ w →
    ∃ (ρ : YoungDiagram) (G : Finset YoungDiagram),
      (∀ ξ, ξ ∈ G ↔ ξ ≤ ρ) ∧ ρ.rowLen 0 = w ∧
      (∀ i : ℕ, ρ.rowLen (i+1) = μ.rowLen i) ∧
      ∀ f : ℕ → ℕ, ∑ ξ ∈ G, f (ξ.rowLen 0) =
        ∑ ν ∈ F, ∑ j ∈ Icc (ν.rowLen 0) w, f j

/-- Summing the width intervals gives the mass and first moment. -/
def H2 : Prop :=
  ∀ (F G : Finset YoungDiagram) (w : ℕ),
    (∀ ν ∈ F, ν.rowLen 0 ≤ w) →
    (∀ f : ℕ → ℕ, ∑ ξ ∈ G, f (ξ.rowLen 0) =
      ∑ ν ∈ F, ∑ j ∈ Icc (ν.rowLen 0) w, f j) →
    G.card + (∑ ν ∈ F, ν.rowLen 0) = F.card * (w+1) ∧
    2 * (∑ ξ ∈ G, ξ.rowLen 0) + (∑ ν ∈ F, (ν.rowLen 0)^2) =
      F.card * w * (w+1) + (∑ ν ∈ F, ν.rowLen 0)

/-- The variance congruence produces an integral last row long enough. -/
def H3 : Prop :=
  ∀ h S T w m U n : ℕ, m + S = h * (w+1) →
    2*U + T = h*w*(w+1) + S →
    0 < m → Nat.Coprime (2*h) m →
    (2*h*n + S^2) % m = (h*T) % m → m*(w+1) ≤ n →
    ∃ v : ℕ, w ≤ v ∧ n + U = m * (v+1)

/-- The remaining uniform arithmetic problem. The paper argument proves
the required abundance away from a sparse exceptional set. -/
def H4 : Prop :=
  ∀ K : ℕ, ∀ᶠ n : ℕ in atTop,
    ∃ b : Fin K → YoungDiagram × ℕ, Function.Injective b ∧
    ∀ i, ∃ F : Finset YoungDiagram,
      let μ := (b i).1
      let w := (b i).2
      let h := F.card
      let S := ∑ ν ∈ F, ν.rowLen 0
      let T := ∑ ν ∈ F, (ν.rowLen 0)^2
      (∀ ν, ν ∈ F ↔ ν ≤ μ) ∧ μ.rowLen 0 ≤ w ∧
        ∃ m : ℕ, m + S = h * (w+1) ∧ 0 < m ∧ Nat.Coprime (2*h) m ∧
          (2*h*n + S^2) % m = (h*T) % m ∧ m*(w+1) ≤ n

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a116473.main := by
  classical
  intro extend moments realize abundance
  have bound (μ : YoungDiagram) (F : Finset YoungDiagram) (w : ℕ)
      (hf : ∀ ν, ν ∈ F ↔ ν ≤ μ) (hw : μ.rowLen 0 ≤ w) : ∀ ν ∈ F, ν.rowLen 0 ≤ w := by
    intro ν hν
    apply le_trans _ hw
    by_contra! h
    have hc : (0,μ.rowLen 0) ∈ ν := mem_iff_lt_rowLen.mpr h
    exact (Nat.lt_irrefl _) (mem_iff_lt_rowLen.mp (((hf ν).mp hν) hc))
  apply Filter.tendsto_atTop.mpr
  intro K
  filter_upwards [abundance K] with n hn
  obtain ⟨b,hb,h⟩ := hn
  have witnesses (i : Fin K) : ∃ ξ : YoungDiagram, numSub ξ = n ∧
      ξ.rowLen 1 = (b i).2 ∧ ∀ j, ξ.rowLen (j+2) = (b i).1.rowLen j := by
    obtain ⟨F,hF,hw,m,hm,hpos,hco,hcong,hsize⟩ := h i
    obtain ⟨ρ,G,hG,hρ,shift,dist⟩ := extend _ _ _ hF hw
    obtain ⟨mass,first⟩ := moments _ _ _ (bound _ _ _ hF hw) dist
    have mg : G.card = m := Nat.add_right_cancel (mass.trans hm.symm)
    obtain ⟨v,hv,hvcount⟩ := realize _ _ _ _ _ _ _ hm first hpos hco hcong hsize
    have hv' : ρ.rowLen 0 ≤ v := hρ.trans_le hv
    obtain ⟨ξ,J,hJ,_,sh,di⟩ := extend _ _ _ hG hv'
    have hmass := (moments _ _ _ (bound _ _ _ hG hv') di).1
    rw [mg,← hvcount] at hmass
    refine ⟨ξ,?_,(sh 0).trans hρ,fun j => (sh (j+1)).trans (shift j)⟩
    have eq : {ν : YoungDiagram | ν ≤ ξ} = (J : Set YoungDiagram) := by
      exact Set.ext fun ν => (hJ ν).symm
    rw [numSub,eq,Set.ncard_coe_finset]
    exact Nat.add_right_cancel hmass
  choose g hnum hwidth hshift using witnesses
  have gi : Function.Injective g := by
    intro i j e
    apply hb
    apply Prod.ext
    · apply SetLike.ext
      rintro ⟨r,s⟩
      rw [mem_iff_lt_rowLen,mem_iff_lt_rowLen,← hshift i r,← hshift j r,e]
    · rw [← hwidth i,← hwidth j,e]
  have hcard := Set.ncard_le_ncard_of_injOn (s := Set.univ)
    (t := {μ : YoungDiagram | numSub μ=n}) g (fun i _ => hnum i) gi.injOn (fiber_finite n)
  simpa [Set.ncard_univ,a] using hcard

end OMA.R_oeis_a116473_R3
