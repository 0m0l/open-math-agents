import OMAReductions.R_Erdos943_erdos_943_R1_H2_R2_H2_R1
import Mathlib

/-!
A primitive representation of M by U²+dV² gives a square root of -d modulo M.
Compare this root with one fixed root. The gcd of the difference with M, and
one of five sectors for U²/M, determine U². Applying this to Bn with d = BD
bounds the number of summands by 5 τ(Bn)², including arbitrary common scales.

The small-prime estimate below adapts the argument of Erdos943Squares in
https://github.com/lefttosolve2/open-math-agents/blob/43b4bbf60b0f3062992bcc27452504a493580090/proofs/Erdos943.erdos_943.R1.H2.R2.H1.lean#L136-L197
-/

open Finset
open scoped Classical
namespace QuadraticMultiplicity

private theorem polyBound (L : ℕ) : ∃ C : ℕ, 0 < C ∧ ∀ e : ℕ, (e+1)^L ≤ C*2^e := by
  have h := isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) L (r:=2) (by norm_num)
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.mp (h.def (show 0 < (1 : ℝ) by norm_num))
  let C := max 2 (B^L)
  have hC : 2 ≤ C := le_max_left _ _
  refine ⟨C,by omega,?_⟩
  intro e
  by_cases hb : B ≤ e+1
  · have he := hB (e+1) hb
    have hv : (e+1)^L ≤ (2 : ℕ)^(e+1) := by
      have hr : ((e+1 : ℕ) : ℝ)^L ≤ (2:ℝ)^(e+1) := by
        simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ((e+1:ℕ):ℝ)^L),
          abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^(e+1))] using he
      exact_mod_cast hr
    exact hv.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ hC)
  · calc
      _ ≤ B^L := Nat.pow_le_pow_left (by omega) L
      _ ≤ C := le_max_right _ _
      _ ≤ C*2^e := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left C (Nat.one_le_pow e 2 (by decide))

private theorem succ_le_two_pow (e : ℕ) : e+1 ≤ (2:ℕ)^e := by
  induction e with
  | zero => decide
  | succ e ih => rw [pow_succ]; omega

/-- The divisor count is bounded by an arbitrarily small positive power. -/
private lemma divisor_bound (L : ℕ) : ∃ K : ℕ, ∀ n : ℕ, n ≠ 0 → n.divisors.card ^ L ≤ K * n := by
  obtain ⟨C,hC,hpoly⟩ := polyBound L
  let B := 2 ^ L
  refine ⟨C^B, ?_⟩
  intro n hn
  let small := n.primeFactors.filter (fun p => p < B)
  let coeff (p : ℕ) := if p < B then C else 1
  have hsmall : small.card ≤ B := by
    rw [← card_range B]
    exact card_le_card (fun p hp => mem_range.mpr (mem_filter.mp hp).2)
  have hpoint (p) (hp : p ∈ n.primeFactors) :
      (n.factorization p+1)^L ≤ coeff p * p ^ n.factorization p := by
    let e := n.factorization p
    change (e+1)^L ≤ coeff p * p ^ e
    by_cases hlt : p < B
    · have t := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.mem_primeFactors.mp hp).1.two_le e)
      simpa only [coeff, if_pos hlt] using (hpoly e).trans t
    · calc
        _ ≤ ((2:ℕ)^e)^L := Nat.pow_le_pow_left (succ_le_two_pow e) L
        _ = B^e := by dsimp [B]; rw [← pow_mul, ← pow_mul, Nat.mul_comm e L]
        _ ≤ _ := by simpa only [coeff, if_neg hlt, one_mul] using Nat.pow_le_pow_left (le_of_not_gt hlt) e
  have hcProd : (∏ p ∈ n.primeFactors, coeff p) = C^small.card := by
    simp only [coeff, prod_ite, prod_const, one_pow, mul_one, small]
  rw [Nat.card_divisors hn, ← prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (coeff p * p ^ n.factorization p) := prod_le_prod' hpoint
    _ = C^small.card * n := by rw [prod_mul_distrib, hcProd, ← Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hC hsmall)

/-- Primitive representations give a root of -d modulo M, also for even M. -/
private lemma slope {M d u v : ℤ} (eq : u^2 + d*v^2 = M) (primitive : IsCoprime u v) :
    ∃ z : ℤ, M ∣ u - z*v ∧ M ∣ z^2 + d := by
  have hv : IsCoprime v M := by
    rw [← eq, show d*v^2 = (d*v)*v by ring]
    exact primitive.symm.pow_right.add_mul_right_right _
  have cancel : IsCoprime M (v^2) := hv.symm.pow_right
  obtain ⟨a,b,h⟩ := hv
  have hz : M ∣ u - (a*u)*v := ⟨b*u, by linear_combination -u*h⟩
  refine ⟨a*u,hz,cancel.dvd_of_dvd_mul_left ?_⟩
  obtain ⟨t,ht⟩ := hz
  exact ⟨1 - t*(u + (a*u)*v), by linear_combination eq - (u + (a*u)*v)*ht⟩

/-- A root class labelled by gcd(M,z-r) gives a square divisibility estimate.
No squarefree or parity condition on d is needed. -/
private lemma root_spacing {M d r z w Δ V : ℤ}
    (hr : M ∣ r^2+d) (hz : M ∣ z^2+d) (hw : M ∣ w^2+d)
    (label : M.gcd (z-r) = M.gcd (w-r)) (hΔ : M ∣ Δ - (z-w)*V) :
    M^2 ∣ 4*d*Δ^2 := by
  let a : ℤ := M.gcd (z-r)
  have hs {x : ℤ} (h : M ∣ x^2+d) : M ∣ (x+r)*(M.gcd (x-r) : ℤ) := by
    rw [Int.dvd_mul_gcd_iff_dvd_mul, show (x+r)*(x-r) = (x^2+d)-(r^2+d) by ring]
    exact dvd_sub h hr
  have h1 : M ∣ (z+r)*a := hs hz
  have h2 : M ∣ (w+r)*a := by unfold a; rw [label]; exact hs hw
  have haz : a ∣ z-r := Int.gcd_dvd_right _ _
  have haw : a ∣ w-r := by unfold a; rw [label]; exact Int.gcd_dvd_right _ _
  have ha : a ∣ z-w := by rw [show z-w = (z-r)-(w-r) by ring]; exact dvd_sub haz haw
  have h3 : M ∣ (z-w)*a := by rw [show (z-w)*a = (z+r)*a-(w+r)*a by ring]; exact dvd_sub h1 h2
  have h4 : M ∣ (z-w)^2 := by rw [sq]; exact h3.trans (mul_dvd_mul_left _ ha)
  have h5 : M ∣ 2*r*(z-w) := by
    rw [show 2*r*(z-w) = (z+r)*(z-w) - (z-w)*(z-r) by ring]
    exact dvd_sub (h1.trans (mul_dvd_mul_left _ ha)) (h3.trans (mul_dvd_mul_left _ haz))
  obtain ⟨t,ht⟩ := hΔ
  have h6 : M ∣ 2*r*Δ := by
    rw [show 2*r*Δ = 2*r*(z-w)*V+M*(2*r*t) by linear_combination 2*r*ht]
    exact dvd_add (dvd_mul_of_dvd_left h5 _) (dvd_mul_right _ _)
  have h7 : M ∣ Δ^2 := by
    rw [show Δ^2 = (z-w)^2*V^2+M*(t*(Δ+(z-w)*V)) by linear_combination (Δ+(z-w)*V)*ht]
    exact dvd_add (dvd_mul_of_dvd_left h4 _) (dvd_mul_right _ _)
  rw [show 4*d*Δ^2 = 4*((r^2+d)*Δ^2) - (2*r*Δ)^2 by ring]
  exact dvd_sub (dvd_mul_of_dvd_right (by rw [sq M]; exact mul_dvd_mul hr h7) _) (pow_dvd_pow_of_dvd h6 _)

/-- Equal labels force a gap of at least M/4 in the squared first coordinates. -/
private lemma gap {M d u v x y r z w : ℤ} (hM : 0 < M) (hd : 0 < d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (f : u^2 + d*v^2 = M) (g : x^2 + d*y^2 = M)
    (hr : M ∣ r^2+d) (hz : M ∣ z^2+d) (hw : M ∣ w^2+d)
    (fz : M ∣ u - z*v) (gw : M ∣ x - w*y)
    (label : M.gcd (z-r) = M.gcd (w-r)) (lt : x^2 < u^2) :
    M ≤ 4*(u^2 - x^2) := by
  have delta : M ∣ u*y-x*v - (z-w)*(v*y) := by
    rw [show u*y-x*v - (z-w)*(v*y) = (u-z*v)*y-(x-w*y)*v by ring]
    exact dvd_sub (dvd_mul_of_dvd_left fz _) (dvd_mul_of_dvd_left gw _)
  have relation : M*(u^2 - x^2) = d*((u*y)^2-(x*v)^2) := by
    linear_combination x^2*f - u^2*g
  have nonzero : u*y-x*v ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he, sub_self, mul_zero] at relation
    exact (mul_pos hM (sub_pos.mpr lt)).ne' relation
  have small := Int.le_of_dvd (by positivity) (root_spacing hr hz hw label delta)
  have step : x*v ≤ u*y := by
    by_contra! h
    have hneg := mul_neg_of_pos_of_neg hd (sub_neg.mpr (pow_lt_pow_left₀ h (by positivity) (by decide : 2 ≠ 0)))
    exact (mul_pos hM (sub_pos.mpr lt)).not_ge (relation.le.trans hneg.le)
  apply Int.le_of_mul_le_mul_left _ hM
  calc
    M*M = M^2 := (sq M).symm
    _ ≤ 4*d*(u*y-x*v)^2 := small
    _ ≤ 4*(d*((u*y)^2-(x*v)^2)) := by
      have hh := mul_nonneg (sub_nonneg.mpr step) (show 0 ≤ x*v by positivity)
      linarith only [mul_nonneg hd.le hh]
    _ = M*(4*(u^2 - x^2)) := by rw [← relation]; ring

private structure Point (d : ℕ) where
  M : ℕ
  u : ℕ
  v : ℕ
  z : ℤ
  pos : 0 < M
  norm : u^2 + d*v^2 = M
  line : (M : ℤ) ∣ (u : ℤ) - z*v
  root : (M : ℤ) ∣ z^2 + d

private noncomputable def reference (M d : ℕ) : ℤ :=
  if h : ∃ r : ℤ, (M : ℤ) ∣ r^2 + d then h.choose else 0

namespace Point
variable {d : ℕ}

private noncomputable def label (p : Point d) := Int.gcd p.M (p.z - reference p.M d)

private def sector (p : Point d) := 4*p.u^2 / p.M

private lemma label_dvd (p : Point d) : p.label ∣ p.M :=
  Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left _ _)

private lemma sector_lt (p : Point d) : p.sector < 5 := by
  apply (Nat.div_lt_iff_lt_mul p.pos).mpr
  have := p.norm
  have := p.pos
  omega

private lemma not_lt (p q : Point d) (hd : 0 < d) (h : p.M = q.M)
    (h₁ : p.label = q.label) (h₂ : p.sector = q.sector) : ¬ q.u^2 < p.u^2 := by
  intro lt
  have hr : (p.M : ℤ) ∣ reference p.M d ^ 2 + d := by
    have ex : ∃ r : ℤ, (p.M : ℤ) ∣ r^2 + d := ⟨_,p.root⟩
    rw [reference, dif_pos ex]
    exact ex.choose_spec
  have eq : (p.u : ℤ)^2 + d*(p.v : ℤ)^2 = p.M := by exact_mod_cast p.norm
  have eq' : (q.u : ℤ)^2 + d*(q.v : ℤ)^2 = p.M := by rw [h]; exact_mod_cast q.norm
  have rq := q.root
  have lq := q.line
  unfold label at h₁
  rw [← h] at rq lq h₁
  have hg := gap (by exact_mod_cast p.pos) (by exact_mod_cast hd)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    eq eq' hr p.root rq p.line lq h₁ (by exact_mod_cast lt)
  have step : p.M + 4*q.u^2 ≤ 4*p.u^2 := by
    have hstep : (p.M : ℤ) + 4*(q.u : ℤ)^2 ≤ 4*(p.u : ℤ)^2 := by linarith only [hg]
    exact_mod_cast hstep
  unfold sector at h₂
  rw [← h] at h₂
  have upper := (Nat.div_lt_iff_lt_mul p.pos).mp
    (show 4*p.u^2 / p.M < 4*q.u^2 / p.M + 1 by omega)
  rw [add_mul, one_mul] at upper
  have := Nat.div_mul_le_self (4*q.u^2) p.M
  omega

end Point

private lemma primitive_point {N X d g a b : ℕ} (hn : 0 < N)
    (f : N = g*(a^2 + d*b^2)) (e : X = g*a^2) :
    ∃ p : Point d, p.M ∣ N ∧ X = N / p.M * p.u^2 := by
  let h := a.gcd b
  have hh : 0 < h := by
    apply Nat.pos_of_ne_zero
    intro hz
    obtain ⟨ha,hb⟩ := Nat.gcd_eq_zero_iff.mp hz
    simp [f,ha,hb] at hn
  let u := a/h
  let v := b/h
  let M := u^2 + d*v^2
  have hu : h*u = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hv : h*v = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hn' : N = g*h^2 * M := by
    calc
      N = g*((h*u)^2 + d*(h*v)^2) := by rw [hu,hv,f]
      _ = _ := by unfold M; ring
  have hm : 0 < M := Nat.pos_of_ne_zero (fun hz => by simp [hn',hz] at hn)
  have hf : (u : ℤ)^2 + (d : ℤ)*(v : ℤ)^2 = M := by unfold M; push_cast; rfl
  have cop : u.Coprime v := Nat.coprime_div_gcd_div_gcd hh
  obtain ⟨z,hz,hr⟩ := slope hf cop.isCoprime
  refine ⟨⟨M,u,v,z,hm,rfl,hz,hr⟩, ?_, ?_⟩
  · exact ⟨g*h^2, hn'.trans (mul_comm _ _)⟩
  · change X = N/M*u^2
    rw [Nat.div_eq_of_eq_mul_left hm hn', e, ← hu]
    ring

private lemma normalize {n x B D : ℕ} (hn : 0 < n) (hB : 0 < B) (hx : x ≤ n)
    (rep : ∃ g u v : ℕ, 0 < g ∧ x = g*(u^2*B) ∧ n-x = g*(v^2*D)) :
    ∃ p : Point (B*D), p.M ∣ B*n ∧ B*x = B*n / p.M * p.u^2 := by
  obtain ⟨g,u,v,_,ex,ey⟩ := rep
  apply primitive_point (g := g) (a := B*u) (b := v) (by positivity)
  · calc
      _ = B*(x+(n-x)) := by rw [Nat.add_sub_of_le hx]
      _ = _ := by rw [ey,ex]; ring
  · rw [ex]; ring

private lemma count_bound {n B D : ℕ} (hn : 0 < n) (hB : 0 < B) (hD : 0 < D)
    (S : Finset ℕ) (hS : ∀ x ∈ S, x ≤ n ∧
      ∃ g u v : ℕ, 0 < g ∧ x = g*(u^2*B) ∧ n-x = g*(v^2*D)) :
    S.card ≤ (B*n).divisors.card^2 * 5 := by
  let F := (B*n).divisors
  rw [sq, ← card_product, ← card_range 5, ← card_product]
  have rep (x : S) := normalize hn hB (hS x x.2).1 (hS x x.2).2
  choose point hd hx using rep
  let key : S → ((F ×ˢ F) ×ˢ range 5 : Finset ((ℕ × ℕ) × ℕ)) := fun x =>
    ⟨(((point x).M,(point x).label),(point x).sector), mem_product.mpr
      ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd x, by positivity⟩,
                       Nat.mem_divisors.mpr ⟨(point x).label_dvd.trans (hd x),by positivity⟩⟩,
       mem_range.mpr (point x).sector_lt⟩⟩
  apply card_le_card_of_injective (f := key)
  intro x y hxy
  have e := congrArg Subtype.val hxy
  simp only [key, Prod.mk.injEq] at e
  obtain ⟨⟨hm,h₁⟩,h₂⟩ := e
  have hd' : 0 < B*D := by positivity
  have es := le_antisymm
    (le_of_not_gt ((point x).not_lt (point y) hd' hm h₁ h₂))
    (le_of_not_gt ((point y).not_lt (point x) hd' hm.symm h₁.symm h₂.symm))
  apply Subtype.ext
  apply Nat.mul_left_cancel hB
  rw [hx x, hx y, hm, es]

end QuadraticMultiplicity

open QuadraticMultiplicity

theorem OMA.solution : OMA.R_Erdos943_erdos_943_R1_H2_R2_H2_R1.H2 := by
  intro k hk
  obtain ⟨K,hK⟩ := divisor_bound (2*(k*3))
  let C := K*5^(k*3)
  refine ⟨C+1,?_⟩
  intro n hn
  have hp : 0 < n := by omega
  obtain ⟨B,hB,hm⟩ := exists_max_image (Icc 1 n)
    (fun b : ℕ => (b*n).divisors.card^2 * 5) ⟨1,mem_Icc.mpr ⟨le_rfl,hp⟩⟩
  obtain ⟨hb,hbn⟩ := mem_Icc.mp hB
  refine ⟨(B*n).divisors.card^2 * 5, ?_, ?_⟩
  · apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    calc
      _ = (B*n).divisors.card ^ (2*(k*3)) * 5^(k*3) := by rw [← pow_mul,mul_pow,← pow_mul]
      _ ≤ K * (B*n) * 5^(k*3) := Nat.mul_le_mul_right _ (hK (B*n) (by positivity))
      _ = C * B * n := by dsimp [C]; ring
      _ ≤ n * n * n := Nat.mul_le_mul_right n (Nat.mul_le_mul (by omega) hbn)
      _ = _ := by ring
  · intro b d hb₀ hb₁ hd _
    refine (count_bound hp hb₀ hd _ ?_).trans (hm b (mem_Icc.mpr ⟨hb₀,hb₁⟩))
    intro x hx
    obtain ⟨hx, h⟩ := mem_filter.mp hx
    exact ⟨Nat.le_of_lt_succ (mem_range.mp hx),h⟩
