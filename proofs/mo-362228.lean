import OMAStatements.S_mo_362228
/- References:
Sean Eberhard, A variant of the capset problem (2020), https://mathoverflow.net/questions/362228/a-variant-of-the-capset-problem
Jordan Ellenberg and Dion Gijswijt, On large subsets of F_q^n with no three-term arithmetic progression (2016), https://arxiv.org/abs/1605.09223
Terence Tao and Will Sawin, Notes on the slice rank of tensors (2016), https://terrytao.wordpress.com/2016/08/24/notes-on-the-slice-rank-of-tensors/
P. Varnavides, On Certain Sets of Positive Density (1959), https://doi.org/10.1112/jlms/s1-34.3.358
-/

-- Problem: A variant of the capset problem
-- Upstream: formal-conjectures statements/mo-362228.lean:0 (declaration OMA.S_mo_362228.main)

open Finset BigOperators
open OMA.S_mo_362228

namespace OMA.Mo362228

abbrev V (p n : ℕ) := Fin n → ZMod p

variable {p : ℕ} [Fact p.Prime]

def midpoint {n : ℕ} (x y : V p n) : V p n :=
  (2 : ZMod p)⁻¹ • (x + y)

theorem two_ne (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact h)
  exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hd)

theorem twice_midpoint (hp : 2 < p) {n : ℕ} (x y : V p n) :
    x + y = 2 • midpoint x y := by
  rw [midpoint, ← Nat.cast_smul_eq_nsmul (R := ZMod p)]
  change x + y = (2 : ZMod p) • ((2 : ZMod p)⁻¹ • (x + y))
  rw [smul_smul, mul_inv_cancel₀ (two_ne hp), one_smul]

theorem midpoint_self (hp : 2 < p) {n : ℕ} (x : V p n) : midpoint x x = x := by
  rw [midpoint, ← two_smul (ZMod p), smul_smul, inv_mul_cancel₀ (two_ne hp), one_smul]

def ProgressionFree {n : ℕ} (S : Finset (V p n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, midpoint x y ∈ S → x = y

noncomputable def neighbors {n : ℕ} (A : Finset (V p n)) (x : V p n) :=
  A.filter fun y => y ≠ x ∧ midpoint x y ∈ A

/-- The neighbors of any vertex in the midpoint graph are progression-free. -/
theorem neighbors_free (hp : 2 < p) {n : ℕ} {A : Finset (V p n)}
    (hA : OnlyDegenerate p n A) {x : V p n} (hx : x ∈ A) :
    ProgressionFree (neighbors A x) := by
  classical
  intro y hy z hz hmid
  simp only [neighbors, mem_filter] at hy hz hmid
  rcases hA x hx y hy.1 z hz.1 (midpoint x y) hy.2.2 (midpoint x z) hz.2.2
      (midpoint y z) hmid.1 (twice_midpoint hp x y) (twice_midpoint hp x z)
      (twice_midpoint hp y z) with h | h | h
  · exact (hy.2.1 h.symm).elim
  · exact (hz.2.1 h.symm).elim
  · exact h

theorem uniform_sum {X Y : Type*} [Fintype X] [Fintype Y]
    [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y)
    (hf : Function.Surjective f) (g : Y → ℝ) :
    (Fintype.card Y : ℝ) * (∑ x, g (f x)) =
      (Fintype.card X : ℝ) * (∑ y, g y) := by
  classical
  have hs (y : Y) : (∑ x, g (f x + y)) = ∑ x, g (f x) := by
    obtain ⟨t, rfl⟩ := hf y
    have hh := Equiv.sum_comp (Equiv.addRight t) (fun x => g (f x))
    change (∑ x, g (f (x + t))) = _ at hh
    simpa only [map_add] using hh
  have ht (x : X) : (∑ y, g (f x + y)) = ∑ y, g y :=
    Equiv.sum_comp (Equiv.addLeft (f x)) g
  calc
    _ = ∑ y : Y, ∑ x : X, g (f x) := by simp
    _ = ∑ y : Y, ∑ x : X, g (f x + y) := sum_congr rfl fun y _ => (hs y).symm
    _ = ∑ x : X, ∑ y : Y, g (f x + y) := sum_comm
    _ = _ := by simp [ht]

abbrev Parameters (p k n : ℕ) := V p n × (Fin k → V p n)

def evaluation {k n : ℕ} (x : V p k) : Parameters p k n →+ V p n where
  toFun t := t.1 + ∑ i, x i • t.2 i
  map_zero' := by simp
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add, sum_add_distrib]
    abel

theorem evaluation_surj {k n : ℕ} (x : V p k) :
    Function.Surjective (evaluation (n := n) x) := by
  intro y
  exact ⟨(y, 0), by simp [evaluation]⟩

theorem evaluation_pair_surj {k n : ℕ} {x y : V p k} (hxy : x ≠ y) :
    Function.Surjective ((evaluation (n := n) x).prod (evaluation y)) := by
  classical
  have h : ∃ i, x i ≠ y i := by simpa [funext_iff] using hxy
  obtain ⟨i, hi⟩ := h
  intro a
  let d : V p n := (y i - x i)⁻¹ • (a.2 - a.1)
  let t : Parameters p k n := (a.1 - x i • d, Pi.single i d)
  have he (z : V p k) : evaluation z t = a.1 - x i • d + z i • d := by
    change a.1 - x i • d + (∑ j, z j • Pi.single i d j) = _
    congr 1
    rw [sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  have hd : (y i - x i) • d = a.2 - a.1 := by
    change (y i - x i) • ((y i - x i)⁻¹ • (a.2 - a.1)) = _
    rw [smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr (Ne.symm hi)), one_smul]
  refine ⟨t, Prod.ext ?_ ?_⟩
  · change evaluation x t = a.1
    rw [he]
    abel
  · change evaluation y t = a.2
    rw [he]
    calc
      _ = (y i - x i) • d + a.1 := by rw [sub_smul]; abel
      _ = _ := by rw [hd]; abel

theorem evaluation_midpoint (hp : 2 < p) {k n : ℕ} (x y : V p k)
    (t : Parameters p k n) :
    evaluation (midpoint x y) t = midpoint (evaluation x t) (evaluation y t) := by
  have htwo : (2 : ZMod p)⁻¹ + 2⁻¹ = 1 := by
    rw [← two_mul, mul_inv_cancel₀ (two_ne hp)]
  change t.1 + (∑ i, ((2 : ZMod p)⁻¹ * (x i + y i)) • t.2 i) =
    (2 : ZMod p)⁻¹ • ((t.1 + ∑ i, x i • t.2 i) + (t.1 + ∑ i, y i • t.2 i))
  simp only [mul_add, add_smul, mul_smul, sum_add_distrib, smul_add, smul_sum]
  have hbase : (2 : ZMod p)⁻¹ • t.1 + (2 : ZMod p)⁻¹ • t.1 = t.1 := by
    rw [← add_smul, htwo, one_smul]
  calc
    _ = ((2 : ZMod p)⁻¹ • t.1 + (2 : ZMod p)⁻¹ • t.1) +
        ((∑ i, (2 : ZMod p)⁻¹ • x i • t.2 i) + ∑ i, (2 : ZMod p)⁻¹ • y i • t.2 i) := by rw [hbase]
    _ = _ := by abel

theorem card_space (n : ℕ) : Fintype.card (V p n) = p ^ n := by
  simp [V, ZMod.card]

end OMA.Mo362228


open Finset BigOperators

namespace OMA.Mo362228

section Diagonal

variable {K X L : Type*} [Field K]

theorem exists_pivots [Fintype L] (v : X → L → K) (S : Finset X) :
    ∃ B ⊆ S, B.card ≤ Fintype.card L ∧
      ∀ x ∈ S, v x ∈ Submodule.span K (v '' (B : Set X)) := by
  classical
  have hb : ∃ B ⊆ S, LinearIndepOn K v (B : Set X) ∧
      ∀ x ∈ S, v x ∈ Submodule.span K (v '' (B : Set X)) := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    | @insert x S hx ih =>
      obtain ⟨B, hB, hlin, hspan⟩ := ih
      by_cases h : v x ∈ Submodule.span K (v '' (B : Set X))
      · refine ⟨B, hB.trans (subset_insert _ _), hlin, ?_⟩
        intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact h
        · exact hspan y hy
      · refine ⟨insert x B, insert_subset_insert _ hB, ?_, ?_⟩
        · simpa only [coe_insert] using hlin.insert h
        · intro y hy
          rcases mem_insert.mp hy with rfl | hy
          · exact Submodule.subset_span ⟨y, by simp, rfl⟩
          · exact Submodule.span_mono (Set.image_mono (by simp)) (hspan y hy)
  obtain ⟨B, hb, hlin, hspan⟩ := hb
  refine ⟨B, hb, ?_, hspan⟩
  have h := hlin.fintype_card_le_finrank
  simpa [Module.finrank_pi] using h

theorem pivot_weight [Fintype X] (v : X → L → K) (B : Finset X) (a : X) (ha : a ∉ B)
    (hm : v a ∈ Submodule.span K (v '' (B : Set X))) :
    ∃ w : X → K, w a = 1 ∧ (∀ x, x ≠ a → x ∉ B → w x = 0) ∧
      (∀ l, ∑ x, w x * v x l = 0) := by
  classical
  have heq : v '' (B : Set X) = Set.range (fun b : B => v b) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [heq, Submodule.mem_span_range_iff_exists_fun] at hm
  obtain ⟨c, hc⟩ := hm
  let w : X → K := fun x => (if x = a then 1 else 0) - ∑ b : B, if x = b then c b else 0
  refine ⟨w, ?_, ?_, ?_⟩
  · have hab (b : B) : a ≠ (b : X) := fun h => ha (h ▸ b.property)
    simp [w, hab]
  · intro x hxa hx
    have hxb (b : B) : x ≠ (b : X) := fun h => hx (h ▸ b.property)
    simp [w, hxa, hxb]
  · intro l
    have hcl : (∑ b : B, c b * v b l) = v a l := by
      simpa using congrFun hc l
    simp only [w, sub_mul, sum_sub_distrib]
    have haux (b : B) : (∑ x, if x = (b : X) then c b * v x l else 0) =
        c b * v b l := by
      simp
    simp only [sum_mul, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
    rw [sum_comm, sum_congr rfl (fun b _ => haux b), hcl, sub_self]

/-- A diagonal tensor supported on all of X needs at least as many slices as
points of X. Three disjoint sets of pivot columns produce weights whose common
support is one point and which annihilate the proposed slices. -/
theorem diagonal_bound [Fintype L] [Fintype X] [DecidableEq X] {I : Type*} [Fintype I]
    (v₁ v₂ v₃ : X → L → K)
    (c : I → K) (f g h : I → X → K)
    (hlow : ∀ i, (∃ l, f i = fun x => v₁ x l) ∨ (∃ l, g i = fun x => v₂ x l) ∨
        (∃ l, h i = fun x => v₃ x l))
    (hdiag : ∀ x y z, (∑ i, c i * f i x * g i y * h i z) =
      if x = y ∧ x = z then 1 else 0) :
    Fintype.card X ≤ 3 * Fintype.card L := by
  classical
  by_contra! hlarge
  let S : Finset X := univ
  obtain ⟨B₁, h₁S, h₁, hs₁⟩ := exists_pivots v₁ S
  obtain ⟨B₂, h₂S, h₂, hs₂⟩ := exists_pivots v₂ (S \ B₁)
  obtain ⟨B₃, h₃S, h₃, hs₃⟩ := exists_pivots v₃ ((S \ B₁) \ B₂)
  have hc₁ := card_sdiff_add_card_eq_card h₁S
  have hc₂ := card_sdiff_add_card_eq_card h₂S
  have hc₃ := card_sdiff_add_card_eq_card h₃S
  have hc : 0 < (((S \ B₁) \ B₂) \ B₃).card := by
    have hS : S.card = Fintype.card X := card_univ
    omega
  obtain ⟨a, ha⟩ := card_pos.mp hc
  have ha₃ := mem_sdiff.mp ha
  have ha₂ := mem_sdiff.mp ha₃.1
  have ha₁ := mem_sdiff.mp ha₂.1
  obtain ⟨u, hua, huz, hu⟩ := pivot_weight v₁ B₁ a ha₁.2 (hs₁ a ha₁.1)
  obtain ⟨w, hwa, hwz, hw⟩ := pivot_weight v₂ B₂ a ha₂.2 (hs₂ a ha₂.1)
  obtain ⟨r, hra, _, hr⟩ := pivot_weight v₃ B₃ a ha₃.2 (hs₃ a ha₃.1)
  let Q : K := ∑ x, ∑ y, ∑ z, (u x * w y * r z) * (∑ i, c i * f i x * g i y * h i z)
  have Qone : Q = 1 := by
    dsimp only [Q]
    simp_rw [hdiag, mul_ite, mul_one, mul_zero]
    have hinner (x y : X) : (∑ z, if x = y ∧ x = z then u x * w y * r z else 0) =
         if x = y then u x * w y * r x else 0 := by
      by_cases hxy : x = y
      · simp [hxy]
      · simp [hxy]
    simp_rw [hinner]
    have hmid (x : X) : (∑ y, if x = y then u x * w y * r x else 0) = u x * w x * r x := by
      simp
    simp_rw [hmid]
    rw [sum_eq_single a]
    · simp [hua, hwa, hra]
    · intro x _ hxa
      by_cases hx : x ∈ B₁
      · have hn : x ∉ B₂ := fun h => (mem_sdiff.mp (h₂S h)).2 hx
        simp [hwz x hxa hn]
      · simp [huz x hxa hx]
    · simp
  have Qzero : Q = 0 := by
    have hswap (F : X → X → X → I → K) :
        (∑ x, ∑ y, ∑ z, ∑ i, F x y z i) = ∑ i, ∑ x, ∑ y, ∑ z, F x y z i := by
      calc
        _ = ∑ x, ∑ y, ∑ i, ∑ z, F x y z i :=
          sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_comm
        _ = ∑ x, ∑ i, ∑ y, ∑ z, F x y z i := sum_congr rfl fun x _ => sum_comm
        _ = _ := sum_comm
    dsimp only [Q]
    simp_rw [mul_sum]
    rw [hswap]
    apply sum_eq_zero
    intro i _
    have hc (x y z : X) : u x * w y * r z * (c i * f i x * g i y * h i z) =
        c i * ((u x * f i x) * ((w y * g i y) * (r z * h i z))) := by ring
    simp_rw [hc]
    have hfactor : (∑ x, ∑ y, ∑ z, c i * ((u x * f i x) * ((w y * g i y) * (r z * h i z)))) =
        c i * ((∑ x, u x * f i x) * ((∑ y, w y * g i y) * (∑ z, r z * h i z))) := by
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_mul, mul_sum, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum, mul_sum, mul_sum]
    rw [hfactor]
    rcases hlow i with ⟨l, hf⟩ | ⟨l, hg⟩ | ⟨l, hh⟩
    · simp [hf, hu]
    · simp [hg, hw]
    · simp [hh, hr]
  exact one_ne_zero (Qone.symm.trans Qzero)

end Diagonal
end OMA.Mo362228


namespace OMA.Mo362228

variable {p : ℕ}

/-- Choose either the constant term or one factor from each copy of the sum. -/
abbrev LocalTerm (p : ℕ) := Option (Fin (p - 1) → Fin 3)

def localDegree (t : LocalTerm p) (j : Fin 3) : ℕ :=
  match t with
  | none => 0
  | some w => (univ.filter fun i => w i = j).card

theorem localDegree_lt [Fact p.Prime] (t : LocalTerm p) (j : Fin 3) :
    localDegree t j < p := by
  have hp := (Fact.out : p.Prime).pos
  cases t with
  | none => exact hp
  | some w =>
    have h := card_le_card (filter_subset (fun i => w i = j) univ)
    simp only [card_univ, Fintype.card_fin] at h
    change (univ.filter fun i => w i = j).card < p
    omega

theorem localDegree_sum (t : LocalTerm p) : (∑ j, localDegree t j) ≤ p - 1 := by
  cases t with
  | none => simp [localDegree]
  | some w =>
    have h := sum_fiberwise (univ : Finset (Fin (p - 1))) w (fun _ => (1 : ℕ))
    simpa [localDegree] using h.le

variable [Fact p.Prime]

def localSign (t : LocalTerm p) : ZMod p :=
  match t with
  | none => 1
  | some _ => -1

theorem local_expand (a : Fin 3 → ZMod p) :
    1 - (∑ j, a j) ^ (p - 1) =
      ∑ t : LocalTerm p, localSign t * ∏ j, a j ^ localDegree t j := by
  classical
  rw [Fintype.sum_option]
  simp only [localSign, localDegree, pow_zero, prod_const_one, mul_one, neg_one_mul, sum_neg_distrib,
    sub_eq_add_neg, add_right_inj, neg_inj]
  calc
    _ = ∏ _i : Fin (p - 1), ∑ j, a j := by simp
    _ = ∑ w : Fin (p - 1) → Fin 3, ∏ i, a (w i) := by
      rw [prod_univ_sum, Fintype.piFinset_univ]
    _ = _ := by
      apply sum_congr rfl
      intro w _
      rw [← prod_fiberwise univ w (fun i => a (w i))]
      apply prod_congr rfl
      intro j _
      rw [← prod_const]
      exact prod_congr rfl fun i hi => congrArg a (mem_filter.mp hi).2

abbrev Exponent (p n : ℕ) := Fin n → Fin p

def degree {n : ℕ} (e : Exponent p n) : ℕ := ∑ i, (e i : ℕ)

abbrev Low (p n : ℕ) := {e : Exponent p n // 3 * degree (p := p) e ≤ n * (p - 1)}

def exponents {n : ℕ} (t : Fin n → LocalTerm p) (j : Fin 3) : Exponent p n :=
  fun i => ⟨localDegree (t i) j, localDegree_lt (t i) j⟩

def monomial {n : ℕ} (e : Exponent p n) (x : V p n) : ZMod p :=
  ∏ i, x i ^ (e i : ℕ)

theorem some_low {n : ℕ} (t : Fin n → LocalTerm p) :
    (3 * degree (exponents t 0) ≤ n * (p - 1)) ∨
    (3 * degree (exponents t 1) ≤ n * (p - 1)) ∨
    (3 * degree (exponents t 2) ≤ n * (p - 1)) := by
  have hc : (∑ j, degree (exponents t j)) ≤ n * (p - 1) := by
    simp only [degree, exponents]
    rw [sum_comm]
    simpa using sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin n))) => localDegree_sum (t i))
  rw [Fin.sum_univ_three] at hc
  omega

theorem tensor_expand {n : ℕ} (a : Fin 3 → V p n) :
    (∏ i, (1 - (∑ j, a j i) ^ (p - 1))) =
      ∑ t : Fin n → LocalTerm p, (∏ i, localSign (t i)) *
        monomial (exponents t 0) (a 0) * monomial (exponents t 1) (a 1) *
        monomial (exponents t 2) (a 2) := by
  classical
  simp_rw [local_expand]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  apply sum_congr rfl
  intro t _
  rw [prod_mul_distrib, prod_comm, Fin.prod_univ_three]
  simp only [monomial, exponents, mul_assoc]

theorem tensor_diag (hp : 2 < p) {n : ℕ} {S : Finset (V p n)}
    (hS : ProgressionFree S) (x y z : S) :
    (∏ i, (1 - ((x : V p n) i + (y : V p n) i + (-(2 : ZMod p)) * (z : V p n) i) ^ (p - 1))) =
      if x = y ∧ x = z then 1 else 0 := by
  classical
  by_cases h : ∀ i, (x : V p n) i + (y : V p n) i + (-(2 : ZMod p)) * (z : V p n) i = 0
  · have hm : midpoint (x : V p n) y = z := by
      funext i
      change (2 : ZMod p)⁻¹ * ((x : V p n) i + (y : V p n) i) = (z : V p n) i
      have hi := h i
      rw [show (x : V p n) i + (y : V p n) i = 2 * (z : V p n) i by linear_combination hi,
        ← mul_assoc, inv_mul_cancel₀ (two_ne hp), one_mul]
    have hxy : x = y := Subtype.ext (hS x x.property y y.property (hm ▸ z.property))
    have hxz : x = z := Subtype.ext (by simpa [hxy, midpoint_self hp] using hm)
    have hpm : p - 1 ≠ 0 := by omega
    rw [if_pos ⟨hxy, hxz⟩]
    apply prod_eq_one
    intro i _
    rw [h i, zero_pow hpm, sub_zero]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hzero : 1 - ((x : V p n) i + (y : V p n) i + (-(2 : ZMod p)) * (z : V p n) i) ^
          (p - 1) = 0 := by
      rw [ZMod.pow_card_sub_one_eq_one hi, sub_self]
    rw [prod_eq_zero (mem_univ i) hzero]
    split_ifs with heq
    · obtain ⟨rfl, rfl⟩ := heq
      exfalso
      apply hi
      ring
    · rfl

theorem cap_card (hp : 2 < p) {n : ℕ} {S : Finset (V p n)}
    (hS : ProgressionFree S) : S.card ≤ 3 * Fintype.card (Low p n) := by
  classical
  rw [← Fintype.card_coe]
  refine diagonal_bound
    (fun (x : S) (e : Low p n) => monomial e.1 x)
    (fun (x : S) (e : Low p n) => monomial e.1 x)
    (fun (x : S) (e : Low p n) => monomial e.1 ((-(2 : ZMod p)) • (x : V p n)))
    (fun t : Fin n → LocalTerm p => ∏ i, localSign (t i))
    (fun t x => monomial (exponents t 0) (x : V p n))
    (fun t x => monomial (exponents t 1) (x : V p n))
    (fun t x => monomial (exponents t 2) ((-(2 : ZMod p)) • (x : V p n))) ?_ ?_
  · intro t
    rcases some_low t with h | h | h
    · exact Or.inl ⟨⟨_, h⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨⟨_, h⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨⟨_, h⟩, rfl⟩)
  · intro x y z
    let a : Fin 3 → V p n := ![(x : V p n), (y : V p n), (-(2 : ZMod p)) • (z : V p n)]
    have he := (tensor_expand a).symm
    have ha (i : Fin n) : (∑ j, a j i) =
        (x : V p n) i + (y : V p n) i + (-(2 : ZMod p)) * (z : V p n) i := by
      rw [Fin.sum_univ_three]
      rfl
    rw [← tensor_diag hp hS x y z]
    have ha₀ : a 0 = (x : V p n) := by simp [a]
    have ha₁ : a 1 = (y : V p n) := by simp [a]
    have ha₂ : a 2 = (-(2 : ZMod p)) • (z : V p n) := by simp [a]
    simpa only [ha, ha₀, ha₁, ha₂] using he

end OMA.Mo362228


open Filter
open scoped Topology

namespace OMA.Mo362228

theorem exists_weight (p : ℕ) (hp : 2 < p) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (∑ j : Fin p, t ^ (3 * (j : ℕ))) < (p : ℝ) * t ^ (p - 1) := by
  let F : ℝ → ℝ := fun t => (∑ j : Fin p, t ^ (3 * (j : ℕ))) - (p : ℝ) * t ^ (p - 1)
  have hF : F 1 = 0 := by simp [F]
  have hp1 : 1 ≤ p := by omega
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) hp1)
  have hs : (∑ j : Fin p, (j : ℝ)) * 2 = (p : ℝ) * ((p : ℝ) - 1) := by
    rw [show (∑ j : Fin p, (j : ℝ)) = ∑ j ∈ range p, (j : ℝ) from
      Fin.sum_univ_eq_sum_range (fun j : ℕ => (j : ℝ)) p]
    have H := congrArg (fun m : ℕ => (m : ℝ)) (sum_range_id_mul_two p)
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, hcast] using H
  have hder : HasDerivAt F ((p : ℝ) * ((p : ℝ) - 1) / 2) 1 := by
    have hsum : HasDerivAt (fun t : ℝ => ∑ j : Fin p, t ^ (3 * (j : ℕ)))
        (∑ j : Fin p, (3 : ℝ) * (j : ℝ)) 1 := by
      apply HasDerivAt.fun_sum
      intro j _
      simpa using (hasDerivAt_pow (3 * (j : ℕ)) (1 : ℝ))
    have hd := hsum.sub ((hasDerivAt_pow (p - 1) (1 : ℝ)).const_mul (p : ℝ))
    have hv : (∑ j : Fin p, (3 : ℝ) * (j : ℝ)) -
          (p : ℝ) * (((p - 1 : ℕ) : ℝ) * (1 : ℝ) ^ (p - 1 - 1)) =
        (p : ℝ) * ((p : ℝ) - 1) / 2 := by
      simp only [one_pow, mul_one, hcast, ← mul_sum]
      linarith
    rw [hv] at hd
    exact hd
  have hpos : 0 < (p : ℝ) * ((p : ℝ) - 1) / 2 := by
    have hh : (2 : ℝ) < p := by exact_mod_cast hp
    exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  have hfilter : 𝓝[<] (1 : ℝ) ≤ 𝓝[{(1 : ℝ)}ᶜ] 1 :=
    nhdsWithin_mono _ (fun x hx => by simpa using (ne_of_lt hx))
  have hsl : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < slope F 1 t :=
    (hder.tendsto_slope.eventually_const_lt hpos).filter_mono hfilter
  have hlt : ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 := self_mem_nhdsWithin
  have hgt : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
  obtain ⟨t, hsl, ht, ht'⟩ := (hsl.and (hgt.and hlt)).exists
  rw [slope_def_field, hF, sub_zero] at hsl
  have hf : F t < 0 := by
    by_contra! hn
    exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos hn (by linarith))) hsl
  exact ⟨t, ht, ht', sub_neg.mp hf⟩

/-- Weight each exponent vector geometrically to bound the number of low-degree monomials. -/
theorem low_card_bound {p : ℕ} (hp : 2 < p) :
    ∃ c : ℝ, 1 ≤ c ∧ c < p ∧ ∀ n, (Fintype.card (Low p n) : ℝ) ≤ c ^ n := by
  classical
  obtain ⟨t, ht, ht', hweight⟩ := exists_weight p hp
  let H := ∑ j : Fin p, t ^ (3 * (j : ℕ))
  let c := H / t ^ (p - 1)
  have hH : 1 ≤ H := by
    let j : Fin p := ⟨0, by omega⟩
    have h := single_le_sum (f := fun j : Fin p => t ^ (3 * (j : ℕ)))
      (fun i (_ : i ∈ (univ : Finset (Fin p))) => pow_nonneg ht.le _) (mem_univ j)
    simpa [H, j] using h
  have hc : 1 ≤ c := by
    apply (le_div_iff₀ (pow_pos ht _)).2
    simpa using (pow_le_one₀ ht.le ht'.le (n := p - 1)).trans hH
  refine ⟨c, hc, (div_lt_iff₀ (pow_pos ht _)).2 hweight, ?_⟩
  intro n
  let S : Finset (Exponent p n) := univ.filter (fun e => 3 * degree e ≤ n * (p - 1))
  have hcard : Fintype.card (Low p n) = S.card :=
    Fintype.card_of_subtype S (by simp [S])
  have hsum : (∑ e : Exponent p n, t ^ (3 * degree e)) = H ^ n := by
    symm
    calc
      H ^ n = ∏ _i : Fin n, ∑ j : Fin p, t ^ (3 * (j : ℕ)) := by simp [H]
      _ = ∑ e : Exponent p n, ∏ i, t ^ (3 * (e i : ℕ)) := by
        rw [prod_univ_sum, Fintype.piFinset_univ]
      _ = _ := by simp only [prod_pow_eq_pow_sum, ← mul_sum, degree]
  rw [hcard, show c ^ n = H ^ n / t ^ (n * (p - 1)) by
    rw [div_pow, ← pow_mul, Nat.mul_comm (p - 1) n]]
  apply (le_div_iff₀ (pow_pos ht _)).2
  calc
    _ = ∑ e ∈ S, t ^ (n * (p - 1)) := by simp
    _ ≤ ∑ e ∈ S, t ^ (3 * degree e) :=
      sum_le_sum fun e he => pow_le_pow_of_le_one ht.le ht'.le (mem_filter.mp he).2
    _ ≤ ∑ e : Exponent p n, t ^ (3 * degree e) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => pow_nonneg ht.le _
    _ = _ := hsum

end OMA.Mo362228


namespace OMA.Mo362228

variable {p : ℕ} [Fact p.Prime]

noncomputable def goodPairs {n : ℕ} (A : Finset (V p n)) : Finset (V p n × V p n) :=
  (A ×ˢ A).filter fun t => midpoint t.1 t.2 ∈ A

noncomputable def distinctPairs {n : ℕ} (A : Finset (V p n)) : Finset (V p n × V p n) :=
  (goodPairs A).filter fun t => t.1 ≠ t.2

theorem mem_goodPairs {n : ℕ} {A : Finset (V p n)} {xy : V p n × V p n} :
    xy ∈ goodPairs A ↔ xy.1 ∈ A ∧ xy.2 ∈ A ∧ midpoint xy.1 xy.2 ∈ A := by
  classical
  simp [goodPairs, and_assoc]

theorem mem_distinctPairs {n : ℕ} {A : Finset (V p n)} {xy : V p n × V p n} :
    xy ∈ distinctPairs A ↔ (xy.1 ∈ A ∧ xy.2 ∈ A ∧ midpoint xy.1 xy.2 ∈ A) ∧ xy.1 ≠ xy.2 := by
  classical
  rw [distinctPairs, mem_filter, mem_goodPairs]

theorem prune {n : ℕ} (B : Finset (V p n)) :
    ∃ S : Finset (V p n), ProgressionFree S ∧ B.card ≤ S.card + (distinctPairs B).card := by
  classical
  let S := B.filter fun x => ∀ y ∈ B, midpoint x y ∈ B → x = y
  have hs : S ⊆ B := filter_subset _ _
  refine ⟨S, ?_, ?_⟩
  · intro x hx y hy hmid
    exact (mem_filter.mp hx).2 y (hs hy) (hs hmid)
  · have hex (x : ↥(B \ S)) : ∃ y, (x.1, y) ∈ distinctPairs B := by
      have hB := (mem_sdiff.mp x.property).1
      have hn := (mem_sdiff.mp x.property).2
      have hfail : ¬∀ y ∈ B, midpoint x y ∈ B → x.1 = y :=
        fun hh => hn (mem_filter.mpr ⟨hB, hh⟩)
      push Not at hfail
      obtain ⟨y, hy, hm, hne⟩ := hfail
      exact ⟨y, mem_distinctPairs.mpr ⟨⟨hB, hy, hm⟩, hne⟩⟩
    let f (x : ↥(B \ S)) : ↥(distinctPairs B) :=
      ⟨(x.1, (hex x).choose), (hex x).choose_spec⟩
    have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun t => t.1.1) he)
    have hcard := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_coe] at hcard
    have hsub := card_sdiff_add_card_eq_card hs
    omega

theorem card_goodPairs {n : ℕ} (A : Finset (V p n)) (C : ℝ)
    (hC : ∀ x ∈ A, ((neighbors A x).card : ℝ) ≤ C) :
    ((goodPairs A).card : ℝ) ≤ A.card * (C + 1) := by
  classical
  let fiber (x : V p n) := A.filter fun y => midpoint x y ∈ A
  have hcard : (goodPairs A).card = ∑ x ∈ A, (fiber x).card := by
    let T := A.sigma fiber
    have he : T.card = (goodPairs A).card := by
      apply card_bij (fun (z : (Σ _ : V p n, V p n)) _ => (z.1, z.2))
      · intro z hz
        have h := mem_sigma.mp hz
        exact mem_goodPairs.mpr ⟨h.1, (mem_filter.mp h.2).1, (mem_filter.mp h.2).2⟩
      · rintro ⟨x, y⟩ _ ⟨u, v⟩ _ he
        cases he
        rfl
      · rintro ⟨x, y⟩ hz
        have h := mem_goodPairs.mp hz
        exact ⟨⟨x, y⟩, mem_sigma.mpr ⟨h.1, mem_filter.mpr ⟨h.2.1, h.2.2⟩⟩, rfl⟩
    rw [← he, card_sigma]
  have hsub (x : V p n) : fiber x ⊆ insert x (neighbors A x) := by
    intro y hy
    by_cases hxy : y = x
    · simp [hxy]
    · have hy' := mem_filter.mp hy
      exact mem_insert_of_mem (mem_filter.mpr ⟨hy'.1, hxy, hy'.2⟩)
  rw [hcard, Nat.cast_sum]
  calc
    _ ≤ ∑ x ∈ A, (C + 1) := by
      apply sum_le_sum
      intro x hx
      have hf := (card_le_card (hsub x)).trans (card_insert_le _ _)
      exact (by exact_mod_cast hf : ((fiber x).card : ℝ) ≤ (neighbors A x).card + 1).trans
        (add_le_add (hC x hx) le_rfl)
    _ = _ := by simp [mul_add]

noncomputable def preimagePoints {k n : ℕ} (A : Finset (V p n)) (t : Parameters p k n) :
    Finset (V p k) :=
  univ.filter fun x => evaluation x t ∈ A

theorem sum_membership {Y : Type*} [Fintype Y] [DecidableEq Y] (A : Finset Y) :
    (∑ y, if y ∈ A then (1 : ℝ) else 0) = A.card := by
  rw [sum_boole, filter_mem_eq_inter, univ_inter]

/-- Pull back A by every affine map from the k-dimensional space. At distinct
arguments the two evaluations are jointly uniform, even when the map collapses
the arguments. The ambient good-pair count therefore includes the diagonal. -/
theorem averaging_bound {k n : ℕ} (hp : 2 < p) (A : Finset (V p n))
    (C D : ℝ) (hC : ∀ S : Finset (V p k), ProgressionFree S → (S.card : ℝ) ≤ C)
    (hD : ((goodPairs A).card : ℝ) ≤ A.card * D) :
    (((p : ℝ) ^ k) / (p : ℝ) ^ n) * A.card ≤
      C + (((p : ℝ) ^ k) / (p : ℝ) ^ n) ^ 2 * (A.card * D) := by
  classical
  let U := Parameters p k n
  let X := V p k
  let Y := V p n
  let B : U → Finset X := preimagePoints A
  let R : ℝ := Fintype.card X
  let Q : ℝ := Fintype.card Y
  let M : ℝ := Fintype.card U
  have hQ : 0 < Q := by dsimp [Q, Y]; rw [card_space]; positivity
  have hM : 0 < M := by dsimp [M]; exact_mod_cast Fintype.card_pos (α := U)
  have hleft : (∑ t : U, ((B t).card : ℝ)) = R * (M / Q * A.card) := by
    have hsingle (x : X) :
        (∑ t : U, if evaluation x t ∈ A then (1 : ℝ) else 0) = M / Q * A.card := by
      have h := uniform_sum (evaluation (n := n) x) (evaluation_surj x)
        (fun y => if y ∈ A then (1 : ℝ) else 0)
      rw [sum_membership] at h
      rw [div_mul_eq_mul_div, eq_div_iff hQ.ne', mul_comm _ Q]
      exact h
    have hcount (t : U) : ((B t).card : ℝ) = ∑ x : X, if evaluation x t ∈ A then 1 else 0 := by
      rw [sum_boole]
      rfl
    calc
      _ = ∑ t : U, ∑ x : X, if evaluation x t ∈ A then 1 else 0 :=
        sum_congr rfl fun t _ => hcount t
      _ = ∑ x : X, ∑ t : U, if evaluation x t ∈ A then 1 else 0 := sum_comm
      _ = _ := by simp [hsingle, R]
  let E : Finset (X × X) := univ.filter fun xy => xy.1 ≠ xy.2
  have hright :
      (∑ t : U, ((distinctPairs (B t)).card : ℝ)) =
        E.card * (M / Q ^ 2 * (goodPairs A).card) := by
    have hpair (xy : X × X) (hxy : xy ∈ E) :
        (∑ t : U, if (evaluation xy.1 t, evaluation xy.2 t) ∈ goodPairs A then (1 : ℝ) else 0) =
          M / Q ^ 2 * (goodPairs A).card := by
      have hne : xy.1 ≠ xy.2 := (mem_filter.mp hxy).2
      have h := uniform_sum ((evaluation (n := n) xy.1).prod (evaluation xy.2))
        (evaluation_pair_surj hne) (fun y => if y ∈ goodPairs A then (1 : ℝ) else 0)
      change (Fintype.card (Y × Y) : ℝ) * _ = M * _ at h
      rw [Fintype.card_prod, Nat.cast_mul, ← pow_two, sum_membership] at h
      rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hQ.ne'), mul_comm _ (Q ^ 2)]
      exact h
    have he (t : U) : (distinctPairs (B t)).card =
        (E.filter fun xy => (evaluation xy.1 t, evaluation xy.2 t) ∈ goodPairs A).card := by
      congr 1
      ext xy
      simp [E, B, preimagePoints, mem_distinctPairs, mem_goodPairs, evaluation_midpoint hp, and_comm]
    have hcount (t : U) : ((distinctPairs (B t)).card : ℝ) = ∑ xy ∈ E,
        if (evaluation xy.1 t, evaluation xy.2 t) ∈ goodPairs A then 1 else 0 := by
      rw [sum_boole, he]
    calc
      _ = ∑ t : U, ∑ xy ∈ E,
          if (evaluation xy.1 t, evaluation xy.2 t) ∈ goodPairs A then 1 else 0 :=
        sum_congr rfl fun t _ => hcount t
      _ = ∑ xy ∈ E, ∑ t : U,
          if (evaluation xy.1 t, evaluation xy.2 t) ∈ goodPairs A then 1 else 0 := sum_comm
      _ = _ := by
        rw [sum_congr rfl (fun xy hxy => hpair xy hxy)]
        simp
  have he : (E.card : ℝ) ≤ R ^ 2 := by
    have h := card_le_univ E
    simpa [R, Fintype.card_prod, Nat.cast_mul, pow_two] using
      (show (E.card : ℝ) ≤ Fintype.card (X × X) by exact_mod_cast h)
  have hprune (t : U) : ((B t).card : ℝ) ≤ C + (distinctPairs (B t)).card := by
    obtain ⟨S, hS, hcard⟩ := prune (B t)
    exact (show ((B t).card : ℝ) ≤ S.card + (distinctPairs (B t)).card by exact_mod_cast hcard).trans
      (add_le_add (hC S hS) le_rfl)
  have hsum := sum_le_sum (fun t (_ : t ∈ (univ : Finset U)) => hprune t)
  rw [hleft, sum_add_distrib, hright, sum_const, card_univ, nsmul_eq_mul] at hsum
  have hbnd : (E.card : ℝ) * (M / Q ^ 2 * (goodPairs A).card) ≤
      R ^ 2 * (M / Q ^ 2 * (A.card * D)) :=
    mul_le_mul he (mul_le_mul_of_nonneg_left hD (by positivity)) (by positivity) (by positivity)
  have H : R * (M / Q * A.card) ≤ M * C + R ^ 2 * (M / Q ^ 2 * (A.card * D)) :=
    hsum.trans (add_le_add le_rfl hbnd)
  have HH : M * (R / Q * A.card) ≤ M * (C + (R / Q) ^ 2 * (A.card * D)) := by
    convert H using 1 <;> ring
  have hfinal := le_of_mul_le_mul_left HH hM
  simpa [R, Q, X, Y, card_space, Nat.cast_pow] using hfinal

end OMA.Mo362228


open Filter

namespace OMA.Mo362228

variable {p : ℕ} [Fact p.Prime]

theorem card_lt_full (hp : 2 < p) {n : ℕ} (hn : 0 < n) (A : Finset (V p n))
    (hA : OnlyDegenerate p n A) : A.card < p ^ n := by
  classical
  have hcard := card_le_univ A
  rw [card_space] at hcard
  by_contra! hge
  have hfull := eq_univ_of_card A (by rw [card_space]; exact hcard.antisymm hge)
  let x : V p n := fun _ => 0
  let y : V p n := fun _ => 1
  let z : V p n := fun _ => 2
  have hall (w : V p n) : w ∈ A := by rw [hfull]; exact mem_univ _
  let i : Fin n := ⟨0, hn⟩
  have h12 : (1 : ZMod p) ≠ 2 := by
    intro he
    have he' : (1 : ZMod p) + 0 = 1 + 1 := by
      rw [add_zero, one_add_one_eq_two]
      exact he
    exact zero_ne_one (add_left_cancel he')
  rcases hA x (hall x) y (hall y) z (hall z) _ (hall _) _ (hall _) _ (hall _)
      (twice_midpoint hp x y) (twice_midpoint hp x z) (twice_midpoint hp y z) with h | h | h
  · exact zero_ne_one (congrFun h i)
  · exact two_ne hp (congrFun h i).symm
  · exact h12 (congrFun h i)

theorem eventually_bound (hp : 2 < p) (c : ℝ) (hc : 1 ≤ c) (hcp : c < p)
    (hcap : ∀ n (S : Finset (V p n)), ProgressionFree S → (S.card : ℝ) ≤ 3 * c ^ n) :
    ∃ β : ℝ, 0 < β ∧ β < p ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset (V p n),
      OnlyDegenerate p n A → (A.card : ℝ) ≤ β ^ n := by
  have hpR : (2 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hc0 : 0 < c := by linarith
  let r := c / p
  have hr : 0 < r := div_pos hc0 hp0
  have hr1 : r < 1 := (div_lt_one hp0).2 hcp
  have hpr : (p : ℝ) * r = c := by dsimp [r]; field_simp
  have hD : ∀ᶠ d : ℕ in atTop, (p : ℝ) * r ^ d < 1 := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).const_mul (p : ℝ)
    rw [mul_zero] at h
    exact h.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨d, hd⟩ := eventually_atTop.mp hD
  let D := max 1 d
  have hDpos : 0 < D := by dsimp [D]; omega
  have hpD : (p : ℝ) * r ^ D < 1 := hd D (le_max_right _ _)
  have hpD0 : 0 ≤ (p : ℝ) * r ^ D := by positivity
  have hK : ∀ᶠ k : ℕ in atTop, 4 * ((p : ℝ) * r ^ D) ^ k ≤ 1 / 2 := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hpD0 hpD).const_mul (4 : ℝ)
    rw [mul_zero] at h
    exact h.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨K, hKs⟩ := eventually_atTop.mp hK
  let q := r ^ ((D : ℝ)⁻¹)
  have hq0 : 0 < q := Real.rpow_pos_of_pos hr _
  have hq1 : q < 1 := Real.rpow_lt_one hr.le hr1 (by positivity)
  have hqD : q ^ D = r := Real.rpow_inv_natCast_pow hr.le hDpos.ne'
  let P := (p : ℝ) * q
  have hP0 : 0 < P := mul_pos hp0 hq0
  have hPp : P < p := by dsimp [P]; nlinarith only [hp0, hq1]
  let β := (P + p) / 2
  have hβ : P < β := by dsimp [β]; linarith
  have hβp : β < p := by dsimp [β]; linarith
  have hβ0 : 0 < β := hP0.trans hβ
  have hN : ∀ᶠ n : ℕ in atTop, (6 / r) * (P / β) ^ n ≤ 1 := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hP0.le hβ0.le) ((div_lt_one hβ0).2 hβ)
    have h := ht.const_mul (6 / r)
    rw [mul_zero] at h
    exact h.eventually_le_const (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨N, hNs⟩ := eventually_atTop.mp hN
  refine ⟨β, hβ0, hβp, max N (D * K), ?_⟩
  intro n hn A hA
  -- In dimension k the degree bound makes the averaged progression count small.
  let k := n / D
  have hkK : K ≤ k := (Nat.le_div_iff_mul_le hDpos).2 (by
    rw [Nat.mul_comm]; exact (le_max_right N (D * K)).trans hn)
  have hkn : D * k ≤ n := by
    have H := Nat.div_add_mod n D
    dsimp [k]
    omega
  have hnD : n ≤ D * k + D := by
    have H := Nat.div_add_mod n D
    have hm := Nat.mod_lt n hDpos
    dsimp [k]
    omega
  let rate := (p : ℝ) ^ k / (p : ℝ) ^ n
  have hrate0 : 0 < rate := by positivity
  have hrateB : rate * (3 * c ^ n + 1) ≤ 1 / 2 := by
    have hcn : 1 ≤ c ^ n := by simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hc n
    calc
      _ ≤ rate * (4 * c ^ n) := mul_le_mul_of_nonneg_left (by linarith) hrate0.le
      _ = 4 * ((p : ℝ) ^ k * r ^ n) := by
        dsimp [rate, r]
        rw [div_pow]
        ring
      _ ≤ 4 * ((p : ℝ) ^ k * r ^ (D * k)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr1.le hkn) (pow_nonneg hp0.le _))
          (by norm_num)
      _ = 4 * ((p : ℝ) * r ^ D) ^ k := by rw [mul_pow, ← pow_mul]
      _ ≤ _ := hKs k hkK
  have hGood := card_goodPairs A (3 * c ^ n) (fun x hx => hcap n _ (neighbors_free hp hA hx))
  have hAvg := averaging_bound hp A (3 * c ^ k) (3 * c ^ n + 1) (hcap k) hGood
  change rate * (A.card : ℝ) ≤ 3 * c ^ k + rate ^ 2 * (A.card * (3 * c ^ n + 1)) at hAvg
  have hterm : rate ^ 2 * (A.card * (3 * c ^ n + 1)) ≤ (rate * A.card) / 2 := by
    calc
      _ = (rate * A.card) * (rate * (3 * c ^ n + 1)) := by ring
      _ ≤ (rate * A.card) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hrateB (by positivity)
      _ = _ := by ring
  have hsize : (A.card : ℝ) ≤ 6 * (p : ℝ) ^ n * r ^ k := by
    have h : rate * (A.card : ℝ) ≤ 6 * c ^ k := by linarith
    have hm : rate * (6 * (p : ℝ) ^ n * r ^ k) = 6 * c ^ k := by
      calc
        _ = 6 * ((p : ℝ) ^ k * r ^ k) := by
          dsimp [rate]
          field_simp
        _ = _ := by rw [← mul_pow, hpr]
    exact le_of_mul_le_mul_left (h.trans_eq hm.symm) hrate0
  have hqNk : r ^ k * r ≤ q ^ n := by
    rw [← hqD, ← pow_mul, ← pow_add]
    exact pow_le_pow_of_le_one hq0.le hq1.le hnD
  have hsize' : (A.card : ℝ) ≤ (6 / r) * P ^ n := by
    calc
      (A.card : ℝ) ≤ 6 * (p : ℝ) ^ n * r ^ k := hsize
      _ ≤ 6 * (p : ℝ) ^ n * (q ^ n / r) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hr).2 hqNk) (by positivity)
      _ = (6 / r) * P ^ n := by dsimp [P]; rw [mul_pow]; ring
  have hb := hNs n ((le_max_left N (D * K)).trans hn)
  calc
    _ ≤ (6 / r) * P ^ n := hsize'
    _ ≤ β ^ n := by
      rw [div_pow] at hb
      calc
        _ = ((6 / r) * (P ^ n / β ^ n)) * β ^ n := by field_simp
        _ ≤ 1 * β ^ n := mul_le_mul_of_nonneg_right hb (pow_nonneg hβ0.le _)
        _ = _ := one_mul _

theorem remove_initial_dimensions (hp : 2 < p) (β : ℝ) (hβ : 0 < β) (hβp : β < p)
    (N : ℕ) (hN : ∀ n ≥ N, ∀ A : Finset (V p n),
      OnlyDegenerate p n A → (A.card : ℝ) ≤ β ^ n) :
    ∃ θ : ℝ, θ < p ∧ ∀ n, ∀ A : Finset (V p n),
      OnlyDegenerate p n A → (A.card : ℝ) ≤ θ ^ n := by
  have hpR : (2 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  let L := max 1 N
  have hL : 0 < L := by dsimp [L]; omega
  let s := 1 - ((p : ℝ) ^ L)⁻¹
  have hpL : (1 : ℝ) ≤ (p : ℝ) ^ L := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ p) L
  have hs0 : 0 ≤ s := by dsimp [s]; exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hpL)
  have hs1 : s < 1 := by dsimp [s]; exact sub_lt_self _ (by positivity)
  let q := s ^ ((L : ℝ)⁻¹)
  have hq0 : 0 ≤ q := Real.rpow_nonneg hs0 _
  have hq1 : q < 1 := Real.rpow_lt_one hs0 hs1 (by positivity)
  have hqL : q ^ L = s := Real.rpow_inv_natCast_pow hs0 hL.ne'
  refine ⟨max β ((p : ℝ) * q), max_lt hβp (by nlinarith only [hp0, hq1]), ?_⟩
  intro n A hA
  by_cases hn : N ≤ n
  · exact (hN n hn A hA).trans (pow_le_pow_left₀ hβ.le (le_max_left _ _) _)
  · by_cases hzero : n = 0
    · subst n
      have h := card_le_univ A
      rw [card_space, pow_zero] at h
      rw [pow_zero]
      exact_mod_cast h
    · have hpos : 0 < n := Nat.pos_of_ne_zero hzero
      have hnL : n ≤ L := (Nat.le_of_lt (Nat.lt_of_not_ge hn)).trans (le_max_right _ _)
      have hc := card_lt_full hp hpos A hA
      have hAc : (A.card : ℝ) ≤ (p : ℝ) ^ n - 1 := by
        have h : A.card + 1 ≤ p ^ n := hc
        have h' : (A.card : ℝ) + 1 ≤ (p : ℝ) ^ n := by exact_mod_cast h
        linarith
      have hpNL : (p : ℝ) ^ n ≤ (p : ℝ) ^ L :=
        pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p) hnL
      have hs : 1 - ((p : ℝ) ^ n)⁻¹ ≤ s := by
        dsimp [s]
        exact sub_le_sub_left (inv_anti₀ (pow_pos hp0 _) hpNL) _
      have hq : s ≤ q ^ n := by rw [← hqL]; exact pow_le_pow_of_le_one hq0 hq1.le hnL
      calc
        _ ≤ (p : ℝ) ^ n - 1 := hAc
        _ = (p : ℝ) ^ n * (1 - ((p : ℝ) ^ n)⁻¹) := by field_simp
        _ ≤ (p : ℝ) ^ n * q ^ n := mul_le_mul_of_nonneg_left (hs.trans hq) (by positivity)
        _ = ((p : ℝ) * q) ^ n := (mul_pow _ _ _).symm
        _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hp0.le hq0) (le_max_right _ _) _

end OMA.Mo362228

open OMA.Mo362228

theorem OMA.solution : type_of% @OMA.S_mo_362228.main := by
  intro p hprime hp
  let _ : Fact p.Prime := ⟨hprime⟩
  obtain ⟨c, hc, hcp, hlow⟩ := low_card_bound hp
  have hcap (n : ℕ) (S : Finset (V p n)) (hS : ProgressionFree S) : (S.card : ℝ) ≤ 3 * c ^ n := by
    have h : (S.card : ℝ) ≤ 3 * (Fintype.card (Low p n) : ℝ) := by
      exact_mod_cast cap_card hp hS
    exact h.trans (mul_le_mul_of_nonneg_left (hlow n) (by norm_num))
  obtain ⟨β, hβ, hβp, N, hN⟩ := eventually_bound hp c hc hcp hcap
  exact remove_initial_dimensions hp β hβ hβp N hN
