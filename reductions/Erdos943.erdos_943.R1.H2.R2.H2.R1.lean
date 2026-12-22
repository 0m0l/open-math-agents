import OMAReductions.R_Erdos943_erdos_943_R1_H2_R2
import Mathlib

/-!
# Erdős 943 via joint truncation on a product of marked lines

Credit: @GearoidDC. See desk note 2550813. The two inputs below remain hypotheses.

For H1 apply OpenAI, Vojta's conjecture and strong Bombieri-Lang, Theorem A (1.1)
to (P¹)^(2q) with the reduced union of all coordinate marks 0,1,∞. This is SNC.
K+D and A are both O(1,...,1). At xᵢ/n the height H is the sum of log(n/gᵢ),
where gᵢ = gcd(xᵢ,n-xᵢ). Each prime over n counts ONCE even at intersections.
Outside n the rᵢ cover every contact. With ε = 1/(4q), εH ≤ (log n)/2,
so for large n the bound is H ≤ 2 log n + ∑ log rᵢ off a fixed proper closed
set. Clear the logarithms and take any nonzero equation on the affine chart.

For H2 sum over g | n. In the maximal order of Q(√(-BD)), the element
Bu + v√(-BD) has norm Bn/g. At most six units and at most τ(Bn/g) ideals
of this norm suffice. Thus 6 τ(n) τ(Bn) is enough when B ≤ n.

The argument below proves grid avoidance, the bounded exceptional count, the
prime support saving after gcd normalization, and the final counting step.
The divided summands need not be powerful.
-/

namespace OMA.R_Erdos943_erdos_943_R1_H2_R2_H2_R1
open Finset
open scoped Classical

/-- Rational product height inequality with an arbitrary prime cover away from n. -/
def H1 : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∃ N : ℕ, ∃ P : MvPolynomial (Fin (2*q)) ℚ, P ≠ 0 ∧
    ∀ n : ℕ, N ≤ n → ∀ x r : Fin (2*q) → ℕ,
    (∀ i, 0 < x i ∧ x i < n ∧ 0 < r i ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ n → p ∣ x i * (n - x i) → p ∣ r i) →
    MvPolynomial.eval (fun i => (x i : ℚ) / n) P ≠ 0 →
    (∏ i, (n / Nat.gcd (x i) (n - x i)) ^ q) ≤ n ^ (2*q) * ∏ i, r i ^ q

/-- Multiplicity for a given pair of normalized square classes, allowing all scales g. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ M : ℕ, M ^ k ≤ n ∧
    ∀ B D : ℕ, 1 ≤ B → B ≤ n → 1 ≤ D → D ≤ n →
      ((range (n+1)).filter fun x =>
        ∃ g u v : ℕ, 0 < g ∧ x = g * (u^2 * B) ∧ n-x = g * (v^2 * D)).card ≤ M

/-- Uniformly few fractions have a large denominator relative to a prime cover. -/
lemma sparse (h : H1) (q : ℕ) (hq : 1 ≤ q) :
    ∃ C N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n → ∀ S : Finset ℕ,
      (∀ x ∈ S, 0 < x ∧ x < n ∧ ∃ r : ℕ, 0 < r ∧
        (∀ p : ℕ, p.Prime → ¬ p ∣ n → p ∣ x * (n-x) → p ∣ r) ∧
        n * r^q < (n / Nat.gcd x (n-x))^q) → S.card ≤ C := by
  obtain ⟨N,P,hP,bound⟩ := h q hq
  refine ⟨P.totalDegree,N,fun n hn hn' S hs => ?_⟩
  by_contra! hsize
  let f := fun x : ℕ => (x : ℚ) / n
  have inj : Function.Injective f := by
    intro x y he
    have e : (x : ℚ) = y := (div_left_inj' (by positivity : (n : ℚ) ≠ 0)).mp he
    exact_mod_cast e
  apply hP
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P (fun _ => S.image f)
  · intro i
    rw [card_image_of_injective _ inj]
    exact lt_of_le_of_lt (P.degreeOf_le_totalDegree i) hsize
  intro t ht
  choose x hx et using fun i => mem_image.mp (ht i)
  have he : (fun i => (x i : ℚ) / n) = t := funext et
  choose r hr cover bad using fun i => (hs _ (hx i)).2.2
  by_contra hne
  have upper := bound n hn x r (fun i =>
    ⟨(hs _ (hx i)).1,(hs _ (hx i)).2.1,hr i,cover i⟩) (by rwa [he])
  have lower : (∏ i, n * r i ^ q) < ∏ i, (n / Nat.gcd (x i) (n - x i)) ^ q :=
    prod_lt_prod_of_nonempty (fun i _ => Nat.mul_pos hn' (pow_pos (hr i) _))
      (fun i _ => bad i) ⟨⟨0,by omega⟩,mem_univ _⟩
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at lower
  exact (not_lt_of_ge upper) lower

private lemma peel {n x g : ℕ} (hx : 0 < x) (hg : g ∣ x) (hd : g ∣ n)
    (power : ∀ p : ℕ, p.Prime → p ∣ x → p^2 ∣ x) :
    ∃ B u : ℕ, 0 < B ∧ 0 < u ∧ x = g * (u^2 * B) ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ n → p ∣ x → p ∣ u := by
  obtain ⟨a,ha⟩ := hg
  have ha' : 0 < a := Nat.pos_of_ne_zero (by intro h; simp [h] at ha; omega)
  obtain ⟨B,u,hB,hu,e,hfree⟩ := Nat.sq_mul_squarefree_of_pos ha'
  have ex : x = g * (u^2 * B) := by rwa [e]
  refine ⟨B,u,hB,hu,ex,fun p hp hpn hpx => ?_⟩
  by_contra hpu
  have hpg : ¬ p ∣ g := fun d => hpn (d.trans hd)
  have co := (hp.coprime_iff_not_dvd.mpr hpg).mul_right
    ((hp.coprime_iff_not_dvd.mpr hpu).pow_right 2)
  have dd := power p hp hpx
  rw [ex, ← mul_assoc] at dd
  exact hp.not_isUnit (hfree p (by rw [← sq]; exact (co.pow_left 2).dvd_of_dvd_mul_left dd))

private lemma small_set {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) :
    ∃ A : Finset ℕ, A.card ^ j ≤ n ∧ (∀ b ∈ A, 1 ≤ b ∧ b ≤ n) ∧
      ∀ b : ℕ, 0 < b → b^j ≤ n → b ∈ A := by
  let A := (Icc 1 n).filter fun b => b^j ≤ n
  have mem (b : ℕ) (hb : 0 < b) (h : b^j ≤ n) : b ∈ A :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hb,(Nat.le_self_pow (by omega : j ≠ 0) b).trans h⟩,h⟩
  have ne : A.Nonempty := ⟨1, mem 1 (by decide) (by simpa using hn)⟩
  refine ⟨A,?_,fun b hb => mem_Icc.mp (mem_filter.mp hb).1,mem⟩
  have hsub : A ⊆ Icc 1 (A.max' ne) := fun b hb =>
    mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hb).1).1, le_max' A b hb⟩
  have hc := card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact (Nat.pow_le_pow_left hc j).trans (mem_filter.mp (max'_mem A ne)).2

private lemma save {u v B D j m n : ℕ} (hu : 0 < u) (hv : 0 < v)
    (e : u^2 * B + v^2 * D = m) (bound : m^(2*j) ≤ n * (u*v)^(2*j)) :
    (B*D)^j ≤ n := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.mul_pos hu hv) (2*j))
  calc
    (u*v)^(2*j) * (B*D)^j = ((u^2 * B) * (v^2 * D))^j := by
      rw [pow_mul, ← mul_pow]
      congr 1
      ring
    _ ≤ (m*m)^j := Nat.pow_le_pow_left (Nat.mul_le_mul (by omega) (by omega)) _
    _ = m^(2*j) := by rw [pow_mul, sq]
    _ ≤ _ := by rwa [mul_comm n] at bound

private lemma combine {s a b k C n : ℕ} (ha : a^(4*k) ≤ n) (hb : b^(4*k) ≤ n)
    (hC : ((C+3)*2)^(4*k) ≤ n) (hs : s ≤ C+2+a*a*b) :
    s^k * 2^k ≤ n := by
  have hn : 1 ≤ n := (Nat.one_le_pow _ _ (by omega : 0 < (C+3)*2)).trans hC
  let A := max a 1
  let M := max b 1
  have hA : A^(4*k) ≤ n := by
    unfold A
    rcases max_choice a 1 with h|h <;> rw [h] <;> simp [ha,hn]
  have hM : M^(4*k) ≤ n := by
    unfold M
    rcases max_choice b 1 with h|h <;> rw [h] <;> simp [hb,hn]
  have hp : 1 ≤ A*A*M :=
    Nat.mul_le_mul (Nat.mul_le_mul (le_max_right a 1) (le_max_right a 1)) (le_max_right b 1)
  have he : s*2 ≤ ((C+3)*2)*A*A*M := by
    have h1 := Nat.mul_le_mul_left (C+2) hp
    have h2 : a*a*b ≤ A*A*M :=
      Nat.mul_le_mul (Nat.mul_le_mul (le_max_left a 1) (le_max_left a 1)) (le_max_left b 1)
    nlinarith
  rw [← mul_pow]
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  rw [← pow_mul, mul_comm k 4]
  refine (Nat.pow_le_pow_left he _).trans ?_
  rw [mul_pow, mul_pow, mul_pow, show n^4 = n*n*n*n by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hC hA) hA) hM

theorem main : H1 → H2 → OMA.R_Erdos943_erdos_943_R1_H2_R2.H2 := by
  intro height forms k hk
  let j := 4*k
  have hj : 1 ≤ j := by unfold j; omega
  obtain ⟨C,N,sparsity⟩ := sparse height (2*j) (by omega)
  obtain ⟨L,form⟩ := forms j hj
  refine ⟨N+L+((C+3)*2)^j+1, fun n hn => ?_⟩
  have hn' : 1 ≤ n := by omega
  obtain ⟨A,hA,memA,inA⟩ := small_set hn' hj
  obtain ⟨M,hM,mult⟩ := form n (by omega)
  let E := (range n).filter fun x => 0 < x ∧ ∃ r : ℕ, 0 < r ∧
    (∀ p : ℕ, p.Prime → ¬ p ∣ n → p ∣ x * (n-x) → p ∣ r) ∧
    n * r^(2*j) < (n / Nat.gcd x (n-x))^(2*j)
  have hE : E.card ≤ C := by
    apply sparsity n (by omega) hn'
    intro x hx
    obtain ⟨hr,hp,he⟩ := mem_filter.mp hx
    exact ⟨hp,mem_range.mp hr,he⟩
  let F := fun t : ℕ × ℕ => (range (n+1)).filter fun x =>
    ∃ g u v : ℕ, 0 < g ∧ x = g * (u^2 * t.1) ∧ n-x = g * (v^2 * t.2)
  have hF : ((A ×ˢ A).biUnion F).card ≤ A.card * A.card * M := by
    rw [← card_product]
    apply card_biUnion_le_card_mul
    intro t ht
    obtain ⟨a,b⟩ := mem_product.mp ht
    exact mult _ _ (memA _ a).1 (memA _ a).2 (memA _ b).1 (memA _ b).2
  have hU : (E ∪ {0,n} ∪ (A ×ˢ A).biUnion F).card ≤ C+2+A.card*A.card*M := by
    have he : ({0,n} : Finset ℕ).card ≤ 2 := by simp [show 0 ≠ n by omega]
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add hE he)) hF)
  apply combine hA hM (show ((C+3)*2)^(4*k) ≤ n by change ((C+3)*2)^j ≤ n; omega)
  refine (card_le_card ?_).trans hU
  intro x hx
  obtain ⟨hr,hx,hy,_⟩ := mem_filter.mp hx
  have hle : x ≤ n := Nat.le_of_lt_succ (mem_range.mp hr)
  by_cases edge : x = 0 ∨ x = n
  · exact mem_union.mpr (.inl (mem_union.mpr (.inr (by simpa using edge))))
  by_cases bad : x ∈ E
  · exact mem_union.mpr (.inl (mem_union.mpr (.inl bad)))
  have hp : 0 < x := by omega
  have hl : x < n := by omega
  let g := Nat.gcd x (n-x)
  have gx : g ∣ x := Nat.gcd_dvd_left _ _
  have gy : g ∣ n-x := Nat.gcd_dvd_right _ _
  have gp := Nat.pos_of_dvd_of_pos gx hp
  have gn : g ∣ n := by simpa [Nat.add_sub_of_le hle] using Nat.dvd_add gx gy
  obtain ⟨B,u,hB,hu,ex,cx⟩ := peel hp gx gn hx
  obtain ⟨D,v,hD,hv,ey,cy⟩ := peel (by omega : 0 < n-x) gy gn hy
  have good : (n/g)^(2*j) ≤ n*(u*v)^(2*j) := by
    by_contra! h
    apply bad
    refine mem_filter.mpr ⟨mem_range.mpr hl,hp,u*v,Nat.mul_pos hu hv,?_,h⟩
    intro p prime outside divides
    rcases prime.dvd_mul.mp divides with h|h
    · exact dvd_mul_of_dvd_left (cx p prime outside h) v
    · exact dvd_mul_of_dvd_right (cy p prime outside h) u
  have eq : u^2*B + v^2*D = n/g := by
    apply Nat.eq_div_of_mul_eq_right gp.ne'
    rw [mul_add, ← ex, ← ey, Nat.add_sub_of_le hle]
  have both := save hu hv eq good
  have ba := inA B hB ((Nat.pow_le_pow_left (Nat.le_mul_of_pos_right B hD) j).trans both)
  have da := inA D hD ((Nat.pow_le_pow_left (Nat.le_mul_of_pos_left D hB) j).trans both)
  exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨(B,D),mem_product.mpr ⟨ba,da⟩,
    mem_filter.mpr ⟨hr,g,u,v,gp,ex,ey⟩⟩))

end OMA.R_Erdos943_erdos_943_R1_H2_R2_H2_R1
