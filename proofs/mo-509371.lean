import OMAStatements.S_mo_509371

open OMA.S_mo_509371 LinearMap Submodule

namespace Mo509371

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

lemma length_le_list (cs : CoxeterSystem M W) {l : List W}
    (h : ∀ t ∈ l, cs.IsReflection t) : reflLength cs l.prod ≤ l.length :=
  Nat.sInf_le ⟨l, rfl, h, rfl⟩

lemma word_prod_eq (cs : CoxeterSystem M W) (l : List B) :
    (l.map cs.simple).prod = cs.wordProd l := by
  induction l with
  | nil => simp [CoxeterSystem.wordProd_nil]
  | cons i l ih => simp [CoxeterSystem.wordProd_cons, ih]

lemma length_word_le (cs : CoxeterSystem M W) (l : List B) :
    reflLength cs (cs.wordProd l) ≤ l.length := by
  rw [← word_prod_eq]
  simpa only [List.length_map] using length_le_list cs
    (l := l.map cs.simple) (by
      intro t ht
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
      exact cs.isReflection_simple i)

lemma length_witness (cs : CoxeterSystem M W) (w : W) :
    ∃ l : List W, l.length = reflLength cs w ∧
      (∀ t ∈ l, cs.IsReflection t) ∧ l.prod = w := by
  apply Nat.sInf_mem (s := {k | ∃ l : List W,
    l.length = k ∧ (∀ t ∈ l, cs.IsReflection t) ∧ l.prod = w})
  obtain ⟨l, _, hl⟩ := cs.exists_isReduced w
  refine ⟨l.length, l.map cs.simple, by simp, ?_, (word_prod_eq cs l).trans hl.symm⟩
  intro t ht
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
  exact cs.isReflection_simple i

lemma length_mul_le (cs : CoxeterSystem M W) (x y : W) :
    reflLength cs (x * y) ≤ reflLength cs x + reflLength cs y := by
  obtain ⟨l, hl, hr, hp⟩ := length_witness cs x
  obtain ⟨m, hm, hs, hq⟩ := length_witness cs y
  have hh := length_le_list cs (l := l ++ m) (by
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact hr t h
    · exact hs t h)
  simpa [List.prod_append, hp, hq, hl, hm] using hh

lemma length_reflection (cs : CoxeterSystem M W) {t : W} (ht : cs.IsReflection t) :
    reflLength cs t = 1 := by
  have hle : reflLength cs t ≤ 1 := Nat.sInf_le
    ⟨[t], rfl, by simpa using ht, by simp⟩
  obtain ⟨l, hl, _, hp⟩ := length_witness cs t
  by_contra hn
  have hnil : l = [] := List.length_eq_zero_iff.mp (by omega)
  subst l
  have he : t = 1 := hp.symm
  have hodd := ht.odd_length
  rw [he] at hodd
  simp at hodd

lemma prod_conj (a : W) (l : List W) :
    (l.map (fun x => a * x * a⁻¹)).prod = a * l.prod * a⁻¹ := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons, List.prod_cons, ih]
    simp [mul_assoc]

-- Conjugating the earlier factors moves a chosen reflection to the front.
lemma factor_mem (cs : CoxeterSystem M W) {l : List W}
    (hl : l.length = reflLength cs l.prod) (hr : ∀ t ∈ l, cs.IsReflection t)
    {t : W} (ht : t ∈ l) : absLE cs t l.prod := by
  have htR := hr t ht
  obtain ⟨a, b, rfl⟩ := List.append_of_mem ht
  have hle := length_le_list cs (l := a.map (fun z => t⁻¹ * z * (t⁻¹)⁻¹) ++ b) (by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hz
      exact (hr r (List.mem_append_left _ hr')).conj _
    · exact hr z (List.mem_append_right _ (List.mem_cons_of_mem _ hz)))
  rw [List.prod_append, prod_conj] at hle
  simp only [inv_inv, List.length_append, List.length_map] at hle
  have he : t⁻¹ * (a ++ t :: b).prod = t⁻¹ * a.prod * t * b.prod := by
    simp [List.prod_append, mul_assoc]
  rw [← he] at hle
  have hlow := length_mul_le cs t (t⁻¹ * (a ++ t :: b).prod)
  simp only [mul_inv_cancel_left] at hlow
  unfold absLE
  rw [length_reflection cs htR] at hlow ⊢
  simp only [List.length_append, List.length_cons] at hl
  omega

lemma self_mem (cs : CoxeterSystem M W) (x : W) : x ∈ P cs x := by
  obtain ⟨l, hl, hr, rfl⟩ := length_witness cs x
  apply Subgroup.list_prod_mem
  intro t ht
  exact Subgroup.subset_closure ⟨hr t ht, factor_mem cs hl hr ht⟩

section Rank

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

noncomputable def delta (ρ : W →* V ≃ₗ[ℝ] V) (w : W) : V →ₗ[ℝ] V :=
  (ρ w).toLinearMap - LinearMap.id

noncomputable def rk (a : V →ₗ[ℝ] V) : ℕ := Module.finrank ℝ a.range

lemma delta_apply (ρ : W →* V ≃ₗ[ℝ] V) (w : W) (v : V) :
    delta ρ w v = ρ w v - v := rfl

lemma delta_mul (ρ : W →* V ≃ₗ[ℝ] V) (u v : W) :
    delta ρ (u * v) = delta ρ u + (ρ u).toLinearMap.comp (delta ρ v) := by
  ext x
  simp only [delta_apply, map_mul, LinearEquiv.mul_apply, LinearMap.add_apply, comp_apply,
    LinearEquiv.coe_coe, map_sub]
  abel

lemma range_add_le (a b : V →ₗ[ℝ] V) : (a + b).range ≤ a.range ⊔ b.range := by
  rintro _ ⟨v, rfl⟩
  exact add_mem ((show a.range ≤ a.range ⊔ b.range from le_sup_left) (mem_range_self a v))
    ((show b.range ≤ a.range ⊔ b.range from le_sup_right) (mem_range_self b v))

lemma rank_add_eq (a b : V →ₗ[ℝ] V) (hab : rk a + rk b ≤ rk (a + b)) :
    Disjoint a.range b.range ∧ (a + b).range = a.range ⊔ b.range := by
  have h₁ := Submodule.finrank_mono (range_add_le a b)
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq a.range b.range
  unfold rk at hab
  constructor
  · rw [disjoint_iff_inf_le]
    have h : Module.finrank ℝ ↥(a.range ⊓ b.range) = 0 := by omega
    exact (Submodule.finrank_eq_zero.mp h).le
  · exact Submodule.eq_of_le_of_finrank_le (range_add_le a b) (by omega)

lemma rank_add_le (a b : V →ₗ[ℝ] V) : rk (a + b) ≤ rk a + rk b := by
  have h₁ := Submodule.finrank_mono (range_add_le a b)
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq a.range b.range
  unfold rk
  omega

lemma rank_comp_le (a b : V →ₗ[ℝ] V) : rk (a.comp b) ≤ rk b := by
  have h : (a.comp b).range = b.range.map a := LinearMap.range_comp b a
  change Module.finrank ℝ ↥(a.comp b).range ≤ Module.finrank ℝ ↥b.range
  calc
    _ = Module.finrank ℝ ↥(b.range.map a) :=
      congrArg (fun s : Submodule ℝ V => Module.finrank ℝ s) h
    _ ≤ _ := Submodule.finrank_map_le a b.range

-- The image and kernel of the first summand determine it in a rank-additive split.
lemma eq_of_splits {a b d e : V →ₗ[ℝ] V} (hsum : a + b = d + e)
    (hra : range a = range d) (hka : ker a = ker d)
    (hab : Disjoint (range a) (range b)) (hde : Disjoint (range d) (range e))
    (hcover : a.range ≤ (a + b).range) : a = d := by
  ext v
  obtain ⟨u, hu⟩ := hcover (mem_range_self a v)
  have hzero {f g : V →ₗ[ℝ] V} (hd : Disjoint f.range g.range)
      (hm : f u + g u ∈ f.range) : g u = 0 := by
    have hg : g u ∈ f.range := by
      have hh := sub_mem hm (mem_range_self f u)
      convert hh using 1
      abel
    have hh : g u ∈ f.range ⊓ g.range := ⟨hg, mem_range_self g u⟩
    rwa [hd.eq_bot, Submodule.mem_bot] at hh
  have hb : b u = 0 := hzero hab (by rw [← LinearMap.add_apply, hu]; exact mem_range_self a v)
  have he : e u = 0 := hzero hde (by rw [← LinearMap.add_apply, ← hsum, hu, ← hra]; exact mem_range_self a v)
  have h₁ : a u = a v := by simpa [hb] using hu
  have h₂ : d u = a v := by
    have heq : (d + e) u = a v := by rwa [← hsum]
    simpa [he] using heq
  have hv : v - u ∈ ker a := by simp [h₁]
  have hv' : v - u ∈ ker d := hka ▸ hv
  have hd := LinearMap.mem_ker.mp hv'
  rw [map_sub, sub_eq_zero] at hd
  exact h₂.symm.trans hd.symm

variable (ρ : W →* V ≃ₗ[ℝ] V)

lemma rank_mul_le (x y : W) : rk (delta ρ (x * y)) ≤ rk (delta ρ x) + rk (delta ρ y) := by
  rw [delta_mul]
  exact (rank_add_le _ _).trans (Nat.add_le_add_left (rank_comp_le _ _) _)

lemma rank_le_length (cs : CoxeterSystem M W)
    (hρ : ∀ t, cs.IsReflection t → rk (delta ρ t) ≤ 1) (w : W) :
    rk (delta ρ w) ≤ reflLength cs w := by
  obtain ⟨l, hl, hr, rfl⟩ := length_witness cs w
  rw [← hl]
  clear hl
  induction l with
  | nil =>
    have hzero : delta ρ 1 = 0 := by ext v; simp [delta_apply]
    change rk (delta ρ (1 : W)) ≤ 0
    rw [hzero]
    simp [rk]
  | cons t l ih =>
    simp only [List.prod_cons, List.length_cons]
    have h := rank_mul_le ρ t l.prod
    have ht := hρ t (hr t (by simp))
    have h₁ := ih (fun s hs => hr s (List.mem_cons_of_mem _ hs))
    omega

lemma prefix_rank (cs : CoxeterSystem M W)
    (hρ : ∀ t, cs.IsReflection t → rk (delta ρ t) ≤ 1)
    {x w : W} (h : absLE cs x w) (hw : reflLength cs w ≤ rk (delta ρ w)) :
    reflLength cs x = rk (delta ρ x) ∧
    Disjoint (delta ρ x).range ((ρ x).toLinearMap.comp (delta ρ (x⁻¹ * w))).range ∧
    (delta ρ w).range = (delta ρ x).range ⊔ ((ρ x).toLinearMap.comp (delta ρ (x⁻¹ * w))).range := by
  have hh : delta ρ w = delta ρ x + (ρ x).toLinearMap.comp (delta ρ (x⁻¹ * w)) := by
    rw [← delta_mul, mul_inv_cancel_left]
  have hx := rank_le_length ρ cs hρ x
  have hy := (rank_comp_le (ρ x).toLinearMap (delta ρ (x⁻¹ * w))).trans
    (rank_le_length ρ cs hρ (x⁻¹ * w))
  unfold absLE at h
  have hsum := rank_add_le (delta ρ x) ((ρ x).toLinearMap.comp (delta ρ (x⁻¹ * w)))
  rw [← hh] at hsum
  obtain ⟨hdis, hrange⟩ := rank_add_eq (delta ρ x)
    ((ρ x).toLinearMap.comp (delta ρ (x⁻¹ * w))) (by rw [← hh]; omega)
  exact ⟨by omega, hdis, hh ▸ hrange⟩

lemma prefix_range_ker (cs : CoxeterSystem M W)
    (hρ : ∀ t, cs.IsReflection t → rk (delta ρ t) ≤ 1)
    {t x : W} (ht : absLE cs t x) (hx : reflLength cs x ≤ rk (delta ρ x)) :
    (delta ρ t).range ≤ (delta ρ x).range ∧ (delta ρ x).ker ≤ (delta ρ t).ker := by
  obtain ⟨_, hd, hr⟩ := prefix_rank ρ cs hρ ht hx
  refine ⟨hr ▸ le_sup_left, ?_⟩
  intro v hv
  have hh : delta ρ x = delta ρ t + (ρ t).toLinearMap.comp (delta ρ (t⁻¹ * x)) := by
    rw [← delta_mul, mul_inv_cancel_left]
  have hz := mem_ker.mp hv
  rw [hh, LinearMap.add_apply] at hz
  have hm : delta ρ t v ∈ ((ρ t).toLinearMap.comp (delta ρ (t⁻¹ * x))).range := by
    rw [eq_neg_of_add_eq_zero_left hz]
    exact neg_mem (mem_range_self _ v)
  have hmem : delta ρ t v ∈ (delta ρ t).range ⊓ ((ρ t).toLinearMap.comp (delta ρ (t⁻¹ * x))).range :=
    ⟨mem_range_self _ v, hm⟩
  rwa [hd.eq_bot, Submodule.mem_bot] at hmem

lemma closure_range_ker (cs : CoxeterSystem M W)
    (hρ : ∀ t, cs.IsReflection t → rk (delta ρ t) ≤ 1)
    {x g : W} (hx : reflLength cs x ≤ rk (delta ρ x)) (hg : g ∈ P cs x) :
    (delta ρ g).range ≤ (delta ρ x).range ∧ (delta ρ x).ker ≤ (delta ρ g).ker := by
  unfold P at hg
  induction hg using Subgroup.closure_induction with
  | mem t ht => exact prefix_range_ker ρ cs hρ ht.2 hx
  | one => simp [delta]
  | mul u v _ _ hu hv =>
    constructor
    · rintro _ ⟨a, rfl⟩
      have h₁ := hu.1 (mem_range_self (delta ρ u) (ρ v a))
      have h₂ := hv.1 (mem_range_self (delta ρ v) a)
      have h := add_mem h₁ h₂
      simp only [delta_apply, map_mul, LinearEquiv.mul_apply] at h ⊢
      convert h using 1
      abel
    · intro a ha
      have h₁ := mem_ker.mp (hu.2 ha)
      have h₂ := mem_ker.mp (hv.2 ha)
      simp only [delta_apply, sub_eq_zero] at h₁ h₂
      exact mem_ker.mpr (by simp [delta_apply, LinearEquiv.mul_apply, h₂, h₁])
  | inv u _ hu =>
    constructor
    · rintro _ ⟨a, rfl⟩
      have h := neg_mem (hu.1 (mem_range_self (delta ρ u) (ρ u⁻¹ a)))
      have hu' : ρ u (ρ u⁻¹ a) = a := by
        rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
        rfl
      simpa [delta_apply, hu', neg_sub] using h
    · intro a ha
      have h := mem_ker.mp (hu.2 ha)
      rw [delta_apply, sub_eq_zero] at h
      have h' := congrArg (ρ u⁻¹) h
      rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one] at h'
      exact mem_ker.mpr (sub_eq_zero.mpr h'.symm)

lemma abstract_result (cs : CoxeterSystem M W) {c : W}
    (hfaith : Function.Injective ρ)
    (hρ : ∀ t, cs.IsReflection t → rk (delta ρ t) ≤ 1)
    (hc : reflLength cs c ≤ rk (delta ρ c)) :
    Set.InjOn (P cs) (prefixes cs c) := by
  intro x hx y hy he
  have hx' : absLE cs x c := hx.2
  have hy' : absLE cs y c := hy.2
  obtain ⟨hrx, hdx, hsx⟩ := prefix_rank ρ cs hρ hx' hc
  obtain ⟨hry, hdy, hsy⟩ := prefix_rank ρ cs hρ hy' hc
  obtain ⟨hxrange, hxker⟩ := closure_range_ker ρ cs hρ hrx.le (he.symm ▸ self_mem cs y)
  obtain ⟨hyrange, hyker⟩ := closure_range_ker ρ cs hρ hry.le (he ▸ self_mem cs x)
  have hxsum : delta ρ c = delta ρ x + (ρ x).toLinearMap.comp (delta ρ (x⁻¹ * c)) := by
    rw [← delta_mul, mul_inv_cancel_left]
  have hysum : delta ρ c = delta ρ y + (ρ y).toLinearMap.comp (delta ρ (y⁻¹ * c)) := by
    rw [← delta_mul, mul_inv_cancel_left]
  have h := eq_of_splits (hxsum.symm.trans hysum) (le_antisymm hyrange hxrange)
    (le_antisymm hxker hyker) hdx hdy (by rw [← hxsum, hsx]; exact le_sup_left)
  apply hfaith
  ext v
  have hh : delta ρ x v = delta ρ y v := DFunLike.congr_fun h v
  change ρ x v - v = ρ y v - v at hh
  exact sub_left_inj.mp hh

end Rank
end Mo509371

open LinearMap
open scoped BigOperators

namespace Mo509371

variable {B : Type} [Fintype B] [DecidableEq B]

-- The second coordinates keep the simple coroots independent even for a singular Gram matrix.
abbrev Space (B : Type) := (B → ℝ) × (B → ℝ)

noncomputable def root (i : B) : Space B := (Pi.single i 1, 0)

noncomputable def coeff (m : ℕ) : ℝ :=
  if m = 0 then 2 else 2 * Real.cos (Real.pi / m)

noncomputable def gram (M : CoxeterMatrix B) (i j : B) : ℝ :=
  if i = j then 2 else -coeff (M i j)

noncomputable def coroot (M : CoxeterMatrix B) (i : B) : Space B →ₗ[ℝ] ℝ :=
  (∑ j : B, gram M i j • (LinearMap.proj (R := ℝ) (φ := fun _ : B => ℝ) j).comp
      (LinearMap.fst ℝ (B → ℝ) (B → ℝ))) +
    (LinearMap.proj (R := ℝ) (φ := fun _ : B => ℝ) i).comp
      (LinearMap.snd ℝ (B → ℝ) (B → ℝ))

lemma coroot_apply (M : CoxeterMatrix B) (i : B) (v : Space B) :
    coroot M i v = (∑ j : B, gram M i j * v.1 j) + v.2 i := by
  simp [coroot, LinearMap.sum_apply, smul_eq_mul]

lemma coroot_root (M : CoxeterMatrix B) (i j : B) :
    coroot M i (root j) = gram M i j := by
  rw [coroot_apply]
  classical
  simp [root, Pi.single_apply, eq_comm]

noncomputable def simpleMap (M : CoxeterMatrix B) (i : B) : Space B →ₗ[ℝ] Space B :=
  LinearMap.id - (coroot M i).smulRight (root i)

lemma simpleMap_apply (M : CoxeterMatrix B) (i : B) (v : Space B) :
    simpleMap M i v = v - coroot M i v • root i := rfl

lemma simpleMap_sq (M : CoxeterMatrix B) (i : B) :
    (simpleMap M i).comp (simpleMap M i) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  change simpleMap M i (simpleMap M i v) = v
  have hh : coroot M i (v - coroot M i v • root i) = -coroot M i v := by
    simp only [map_sub, map_smul, coroot_root, gram, ite_true, smul_eq_mul]
    ring
  rw [simpleMap_apply M i, simpleMap_apply M i, hh, neg_smul]
  abel

noncomputable def simpleAct (M : CoxeterMatrix B) (i : B) : Space B ≃ₗ[ℝ] Space B :=
  LinearEquiv.ofLinearMap (simpleMap M i) (simpleMap M i) (simpleMap_sq M i) (simpleMap_sq M i)

lemma simpleAct_apply (M : CoxeterMatrix B) (i : B) (v : Space B) :
    simpleAct M i v = v - coroot M i v • root i := rfl

lemma simpleAct_sq (M : CoxeterMatrix B) (i : B) :
    simpleAct M i * simpleAct M i = 1 := by
  ext1 v
  exact DFunLike.congr_fun (simpleMap_sq M i) v

lemma simpleAct_other (M : CoxeterMatrix B) {i j : B} (h : i ≠ j) :
    simpleAct M i (root j) = coeff (M i j) • root i + root j := by
  simp [simpleAct_apply, coroot_root, gram, h, sub_eq_add_neg, add_comm]

lemma simpleAct_self (M : CoxeterMatrix B) (i : B) :
    simpleAct M i (root i) = -root i := by
  rw [simpleAct_apply, coroot_root]
  simp only [gram, ite_true]
  module

-- These coefficients describe the roots along an alternating word.
noncomputable def p (m n : ℕ) : ℝ :=
  if m = 0 then n else Real.sin (n * (Real.pi / m)) / Real.sin (Real.pi / m)

lemma angle_pos {m : ℕ} (hm : 2 ≤ m) : 0 < Real.pi / (m : ℝ) := by
  have : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  positivity

lemma angle_lt {m : ℕ} (hm : 2 ≤ m) : Real.pi / (m : ℝ) < Real.pi := by
  have h : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  exact (div_lt_iff₀ (lt_trans zero_lt_one h)).mpr (by nlinarith [Real.pi_pos])

lemma sin_angle_pos {m : ℕ} (hm : 2 ≤ m) : 0 < Real.sin (Real.pi / (m : ℝ)) :=
  Real.sin_pos_of_pos_of_lt_pi (angle_pos hm) (angle_lt hm)

lemma p_zero (m : ℕ) : p m 0 = 0 := by simp [p]

lemma p_one {m : ℕ} (hm : m = 0 ∨ 2 ≤ m) : p m 1 = 1 := by
  rcases hm with rfl | hm
  · simp [p]
  have hn : m ≠ 0 := by omega
  simp [p, hn, (sin_angle_pos hm).ne']

lemma p_step (m n : ℕ) : p m (n + 2) = coeff m * p m (n + 1) - p m n := by
  by_cases hm : m = 0
  · simp [p, coeff, hm]; ring
  simp only [p, coeff, if_neg hm, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  generalize hθ : Real.pi / (m : ℝ) = θ
  have hh : ((n : ℝ) + 2) * θ = ((n : ℝ) + 1) * θ + θ := by ring
  have hh' : (n : ℝ) * θ = ((n : ℝ) + 1) * θ - θ := by ring
  rw [hh, hh', Real.sin_add, Real.sin_sub]
  by_cases hs : Real.sin θ = 0
  · simp [hs]
  field_simp
  ring

lemma p_nonneg {m n : ℕ} (hm : m = 0 ∨ (2 ≤ m ∧ n ≤ m)) : 0 ≤ p m n := by
  rcases hm with rfl | ⟨hm, hn⟩
  · simp [p]
  have hn0 : m ≠ 0 := by omega
  rw [p, if_neg hn0]
  have hθ : 0 < Real.pi / (m : ℝ) := angle_pos hm
  have hbound : (n : ℝ) * (Real.pi / (m : ℝ)) ≤ Real.pi := by
    have hc : (n : ℝ) ≤ m := by exact_mod_cast hn
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hn0
    calc
      _ ≤ (m : ℝ) * (Real.pi / (m : ℝ)) := mul_le_mul_of_nonneg_right hc hθ.le
      _ = Real.pi := by field_simp
  exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hbound) (sin_angle_pos hm).le

lemma p_period {m : ℕ} (hm : 2 ≤ m) : p m (2 * m) = 0 ∧ p m (2 * m + 1) = 1 := by
  have hm0 : m ≠ 0 := by omega
  have hmc : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  have he : (2 * (m : ℝ)) * (Real.pi / m) = 2 * Real.pi := by field_simp
  have he' : (2 * (m : ℝ) + 1) * (Real.pi / m) = Real.pi / m + 2 * Real.pi := by
    rw [add_mul, he, one_mul, add_comm]
  simp [p, hm0, he, he', Real.sin_add_two_pi, Real.sin_two_pi, (sin_angle_pos hm).ne']

noncomputable def altAct (M : CoxeterMatrix B) (i j : B) (n : ℕ) : Space B ≃ₗ[ℝ] Space B :=
  ((CoxeterSystem.alternatingWord i j n).map (simpleAct M)).prod

lemma altAct_root (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j) (n : ℕ) :
    altAct M i j n (root i) =
      p (M i j) (n + 1) • root (if Even n then i else j) +
      p (M i j) n • root (if Even n then j else i) := by
  have hm : M i j = 0 ∨ 2 ≤ M i j := by
    have h := M.off_diagonal i j hij
    omega
  have hsym : M j i = M i j := M.symmetric j i
  induction n with
  | zero => simp [altAct, CoxeterSystem.alternatingWord, p_zero, p_one hm]
  | succ n ih =>
    rw [altAct, CoxeterSystem.alternatingWord_succ', List.map_cons, List.prod_cons,
      LinearEquiv.mul_apply, ← altAct, ih]
    have hpar : Even (n + 1) ↔ ¬Even n := Nat.even_add_one
    rw [p_step]
    by_cases hn : Even n
    · have hnext : ¬ Even (n + 1) := fun h => (hpar.mp h) hn
      simp only [if_pos hn, if_neg hnext, map_add, map_smul,
        simpleAct_other M hij.symm, simpleAct_self, hsym]
      module
    · have hnext : Even (n + 1) := hpar.mpr hn
      simp only [if_neg hn, if_pos hnext, map_add, map_smul,
        simpleAct_other M hij, simpleAct_self]
      module

lemma altAct_even (M : CoxeterMatrix B) (i j : B) (m : ℕ) :
    altAct M i j (2 * m) = (simpleAct M i * simpleAct M j) ^ m := by
  induction m with
  | zero => simp [altAct, CoxeterSystem.alternatingWord]
  | succ m ih =>
    have h : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h, altAct, CoxeterSystem.alternatingWord_succ,
      CoxeterSystem.alternatingWord_succ]
    simp only [List.concat_eq_append, List.map_append, List.prod_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_succ, mul_assoc]
    rw [← altAct, ih]

lemma liftable (M : CoxeterMatrix B) : M.IsLiftable (simpleAct M) := by
  intro i j
  by_cases hij : i = j
  · subst j
    rw [M.diagonal, pow_one, simpleAct_sq]
  by_cases hm : M i j = 0
  · rw [hm, pow_zero]
  let m := M i j
  have hm₂ : 2 ≤ m := by
    have hh := M.off_diagonal i j hij
    change m ≠ 0 at hm
    change m ≠ 1 at hh
    omega
  let a := coeff m
  let g := (simpleAct M i * simpleAct M j) ^ m
  let g' := (simpleAct M j * simpleAct M i) ^ m
  have hsym : M j i = m := M.symmetric j i
  have hgi : g (root i) = root i := by
    dsimp only [g]
    rw [← altAct_even M i j m, altAct_root M hij, show M i j = m by rfl]
    have he : Even (2 * m) := ⟨m, by omega⟩
    simp [he, (p_period hm₂).1, (p_period hm₂).2]
  have hg'j : g' (root j) = root j := by
    dsimp only [g']
    rw [← altAct_even M j i m, altAct_root M (Ne.symm hij), hsym]
    have he : Even (2 * m) := ⟨m, by omega⟩
    simp [he, (p_period hm₂).1, (p_period hm₂).2]
  have hgcomm : g * simpleAct M i = simpleAct M i * g' := by
    change (simpleAct M i * simpleAct M j) ^ m * simpleAct M i =
      simpleAct M i * (simpleAct M j * simpleAct M i) ^ m
    exact (show SemiconjBy (simpleAct M i)
      (simpleAct M j * simpleAct M i) (simpleAct M i * simpleAct M j) by
        exact (mul_assoc _ _ _).symm).pow_right m |>.symm
  have hgj : g (root j) = root j := by
    have hh := DFunLike.congr_fun hgcomm (root j)
    simp only [LinearEquiv.mul_apply, hg'j, simpleAct_other M hij, map_add, map_smul, hgi] at hh
    exact add_left_cancel hh
  have ha : 4 - a * a ≠ 0 := by
    have hh : a = 2 * Real.cos (Real.pi / (m : ℝ)) := by
      unfold a coeff
      rw [if_neg hm]
    rw [hh]
    have hs := sin_angle_pos hm₂
    have ht := Real.sin_sq_add_cos_sq (Real.pi / (m : ℝ))
    nlinarith [sq_pos_of_pos hs]
  have ha' : 4 - a ^ 2 ≠ 0 := by simpa [pow_two] using ha
  change g = 1
  ext1 v
  let x := (2 * coroot M i v + a * coroot M j v) / (4 - a * a)
  let y := (a * coroot M i v + 2 * coroot M j v) / (4 - a * a)
  let r := v - x • root i - y • root j
  have hi : coroot M i r = 0 := by
    simp only [r, map_sub, map_smul, coroot_root, gram, if_neg hij, smul_eq_mul]
    change coroot M i v - x * 2 - y * -a = 0
    dsimp [x, y]
    field_simp [ha, ha']
    ring
  have hj : coroot M j r = 0 := by
    simp only [r, map_sub, map_smul, coroot_root, gram, if_neg (Ne.symm hij),
      smul_eq_mul, hsym]
    change coroot M j v - x * -a - y * 2 = 0
    dsimp [x, y]
    field_simp [ha, ha']
    ring
  have hr : g r = r := by
    have hf : (simpleAct M i * simpleAct M j) r = r := by
      simp [LinearEquiv.mul_apply, simpleAct_apply, hi, hj]
    have hp : ∀ n : ℕ, ((simpleAct M i * simpleAct M j) ^ n) r = r := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih => rw [pow_succ, LinearEquiv.mul_apply, hf, ih]
    exact hp m
  have hv : v = r + x • root i + y • root j := by dsimp [r]; abel
  change g v = v
  calc
    g v = g (r + x • root i + y • root j) := congrArg g hv
    _ = r + x • root i + y • root j := by simp only [map_add, map_smul, hr, hgi, hgj]
    _ = v := hv.symm

variable {W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def rep (cs : CoxeterSystem M W) : W →* Space B ≃ₗ[ℝ] Space B :=
  cs.lift ⟨simpleAct M, liftable M⟩

lemma rep_simple (cs : CoxeterSystem M W) (i : B) : rep cs (cs.simple i) = simpleAct M i :=
  cs.lift_apply_simple (liftable M) i

lemma rep_alt (cs : CoxeterSystem M W) (i j : B) (n : ℕ) :
    rep cs (cs.wordProd (CoxeterSystem.alternatingWord i j n)) = altAct M i j n := by
  unfold altAct
  generalize CoxeterSystem.alternatingWord i j n = l
  induction l with
  | nil => simp [CoxeterSystem.wordProd_nil]
  | cons k l ih => simp [CoxeterSystem.wordProd_cons, rep_simple, ih]


-- Peel off a longest alternating suffix while preserving the length sum.
lemma alternating_suffix (cs : CoxeterSystem M W) {w : W} {i j : B}
    (hij : i ≠ j) (hi : ¬ cs.IsRightDescent w i) (hj : cs.IsRightDescent w j) :
    ∃ u n, w = u * cs.wordProd (CoxeterSystem.alternatingWord i j n) ∧
      cs.length u + n = cs.length w ∧ 0 < n ∧
      (M i j = 0 ∨ n < M i j) ∧
      ¬ cs.IsRightDescent u i ∧ ¬ cs.IsRightDescent u j := by
  classical
  let m := M i j
  have hm₁ : m ≠ 1 := M.off_diagonal i j hij
  let good (k : ℕ) := ∃ u n, cs.length u = k ∧ w = u * cs.wordProd (CoxeterSystem.alternatingWord i j n) ∧
    k + n = cs.length w ∧ (m = 0 ∨ n ≤ m)
  have hj' := (cs.isRightDescent_iff.mp hj)
  have hgood : good (cs.length (w * cs.simple j)) := by
    refine ⟨w * cs.simple j, 1, rfl, ?_, hj', ?_⟩
    · simp [CoxeterSystem.wordProd_cons, CoxeterSystem.alternatingWord,
        CoxeterSystem.wordProd_nil, mul_assoc]
    · omega
  have hex : ∃ k, good k := ⟨_, hgood⟩
  obtain ⟨u, n, hlen, hw, hsum, hn⟩ := Nat.find_spec hex
  have hmin := Nat.find_min' hex hgood
  have hnpos : 0 < n := by omega
  have hlt : m = 0 ∨ n < m := by
    by_cases hz : m = 0
    · exact Or.inl hz
    refine Or.inr (lt_of_le_of_ne (hn.resolve_left hz) ?_)
    intro he
    have hb : cs.wordProd (CoxeterSystem.alternatingWord i j n) = cs.wordProd (CoxeterSystem.alternatingWord j i n) := by
      rw [he]
      have hsym : M j i = m := M.symmetric j i
      simpa only [CoxeterSystem.braidWord, hsym] using cs.wordProd_braidWord_eq i j
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hw' : w = (u * cs.wordProd (CoxeterSystem.alternatingWord i j r)) * cs.simple i := by
      rw [hw, hb, hr, CoxeterSystem.alternatingWord_succ]
      simp [List.concat_eq_append, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_cons,
        CoxeterSystem.wordProd_nil, mul_assoc]
    have hwi : w * cs.simple i = u * cs.wordProd (CoxeterSystem.alternatingWord i j r) := by
      rw [hw']
      simp [mul_assoc]
    have hbound := (cs.length_mul_le u (cs.wordProd (CoxeterSystem.alternatingWord i j r))).trans
      (Nat.add_le_add_left (by simpa using cs.length_wordProd_le (CoxeterSystem.alternatingWord i j r)) _)
    have hnot := cs.length_mul_simple w i
    rw [hwi] at hnot
    have hdes : cs.IsRightDescent w i := by
      apply cs.isRightDescent_iff.mpr
      rw [hwi]
      omega
    exact hi hdes
  let k := if Even n then j else i
  have hk : ¬ cs.IsRightDescent u k := by
    intro hd
    have hd' := cs.isRightDescent_iff.mp hd
    have hgood' : good (cs.length (u * cs.simple k)) := by
      refine ⟨u * cs.simple k, n + 1, rfl, ?_, by omega, ?_⟩
      · rw [CoxeterSystem.alternatingWord_succ', CoxeterSystem.wordProd_cons, ← show k =
          (if Even n then j else i) from rfl, hw]
        simp [mul_assoc]
      · omega
    have hh := Nat.find_min' hex hgood'
    omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  let k' := if Even r then j else i
  have hk' : ¬ cs.IsRightDescent u k' := by
    intro hd
    have hd' := cs.isRightDescent_iff.mp hd
    have hbound := cs.length_mul_le (u * cs.simple k') (cs.wordProd (CoxeterSystem.alternatingWord i j r))
    have halt : cs.length (cs.wordProd (CoxeterSystem.alternatingWord i j r)) ≤ r := by
      simpa using cs.length_wordProd_le (CoxeterSystem.alternatingWord i j r)
    have hw' : w = (u * cs.simple k') * cs.wordProd (CoxeterSystem.alternatingWord i j r) := by
      rw [hw, hr, CoxeterSystem.alternatingWord_succ', CoxeterSystem.wordProd_cons]
      exact (mul_assoc _ _ _).symm
    rw [← hw'] at hbound
    omega
  refine ⟨u, n, hw, by omega, hnpos, hlt, ?_, ?_⟩
  · by_cases h : Even r
    · have hh : ¬ Even n := by rw [hr, Nat.even_add_one]; exact not_not_intro h
      simpa [k, hh] using hk
    · simpa [k', h] using hk'
  · by_cases h : Even r
    · simpa [k', h] using hk'
    · have hh : Even n := by rw [hr, Nat.even_add_one]; exact h
      simpa [k, hh] using hk

lemma positive_root (cs : CoxeterSystem M W) (w : W) (i : B)
    (hi : ¬ cs.IsRightDescent w i) (k : B) : 0 ≤ (rep cs w (root i)).1 k := by
  classical
  generalize he : cs.length w = l
  induction l using Nat.strong_induction_on generalizing w i with
  | h l ih =>
    by_cases hw : w = 1
    · subst w
      rw [map_one]
      change 0 ≤ (root i).1 k
      simp only [root, Pi.single_apply]
      split <;> norm_num
    obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw
    have hij : i ≠ j := by
      rintro rfl
      exact hi hj
    obtain ⟨u, n, hwu, hlen, hn, hm, hui, huj⟩ := alternating_suffix cs hij hi hj
    have hlu : cs.length u < l := by omega
    have hil := ih (cs.length u) hlu u i hui rfl
    have hjl := ih (cs.length u) hlu u j huj rfl
    have hp : 0 ≤ p (M i j) (n + 1) := p_nonneg (by
      rcases hm with heq | hlt
      · exact Or.inl heq
      · exact Or.inr ⟨by omega, by omega⟩)
    have hq : 0 ≤ p (M i j) n := p_nonneg (by
      rcases hm with heq | hlt
      · exact Or.inl heq
      · exact Or.inr ⟨by omega, hlt.le⟩)
    rw [hwu, map_mul, LinearEquiv.mul_apply, rep_alt, altAct_root M hij]
    by_cases hn' : Even n
    · simp only [if_pos hn', map_add, map_smul, Prod.fst_add,
        Pi.add_apply]
      exact add_nonneg (mul_nonneg hp hil) (mul_nonneg hq hjl)
    · simp only [if_neg hn', map_add, map_smul, Prod.fst_add,
        Pi.add_apply]
      exact add_nonneg (mul_nonneg hp hjl) (mul_nonneg hq hil)

lemma faithful (cs : CoxeterSystem M W) : Function.Injective (rep cs) := by
  have hker : ∀ w : W, rep cs w = 1 → w = 1 := by
    intro w h
    by_contra hn
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hn
    have hu : ¬ cs.IsRightDescent (w * cs.simple i) i := by
      intro hd
      have hh := cs.isRightDescent_iff.mp hd
      have hh' := cs.isRightDescent_iff.mp hi
      simp [mul_assoc] at hh
      omega
    have hp := positive_root cs (w * cs.simple i) i hu i
    rw [map_mul, h, one_mul, rep_simple, simpleAct_self] at hp
    norm_num [root] at hp
  intro g h he
  have hh : rep cs (g⁻¹ * h) = 1 := by rw [map_mul, map_inv, he, inv_mul_cancel]
  exact inv_mul_eq_one.mp (hker _ hh)

lemma rep_snd (cs : CoxeterSystem M W) (w : W) (v : Space B) :
    (rep cs w v).2 = v.2 := by
  obtain ⟨l, rfl⟩ := cs.wordProd_surjective w
  induction l with
  | nil => simp [CoxeterSystem.wordProd_nil]
  | cons i l ih =>
    simp [CoxeterSystem.wordProd_cons, LinearEquiv.mul_apply, rep_simple, simpleAct_apply, root, ih]

lemma word_coord (cs : CoxeterSystem M W) {l : List B} {i : B} (hi : i ∉ l) (v : Space B) :
    (rep cs (cs.wordProd l) v).1 i = v.1 i := by
  induction l with
  | nil => simp [CoxeterSystem.wordProd_nil]
  | cons j l ih =>
    have hn : i ≠ j := fun h => hi (h ▸ List.mem_cons_self)
    have ht : i ∉ l := fun h => hi (List.mem_cons_of_mem _ h)
    simp [CoxeterSystem.wordProd_cons, LinearEquiv.mul_apply, rep_simple, simpleAct_apply,
      root, hn, ih ht]

lemma word_fix (cs : CoxeterSystem M W) {l : List B} (hn : l.Nodup) {v : Space B}
    (hv : rep cs (cs.wordProd l) v = v) :
    ∀ i ∈ l, coroot M i v = 0 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hnod := List.nodup_cons.mp hn
    have ht : rep cs (cs.wordProd l) v = v := by
      apply Prod.ext
      · funext j
        by_cases h : j = i
        · subst j
          exact word_coord cs hnod.1 v
        · have hh := congrArg (fun z : Space B => z.1 j) hv
          simpa [CoxeterSystem.wordProd_cons, LinearEquiv.mul_apply, rep_simple,
            simpleAct_apply, root, Pi.single_apply, h, Ne.symm h] using hh
      · exact rep_snd cs _ _
    have hs : simpleAct M i v = v := by
      simpa [CoxeterSystem.wordProd_cons, LinearEquiv.mul_apply, rep_simple, ht] using hv
    have hzero : coroot M i v = 0 := by
      have hh := congrArg (fun z : Space B => z.1 i) hs
      simp [simpleAct_apply, root] at hh
      linarith
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hzero
    · exact ih hnod.2 ht _ hj


lemma reflection_rank (cs : CoxeterSystem M W) (t : W) (ht : cs.IsReflection t) :
    rk (delta (rep cs) t) ≤ 1 := by
  obtain ⟨w, i, rfl⟩ := ht
  let L : ℝ →ₗ[ℝ] Space B := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (rep cs w (root i))
  have hr : (delta (rep cs) (w * cs.simple i * w⁻¹)).range ≤ L.range := by
    rintro _ ⟨v, rfl⟩
    refine ⟨-coroot M i (rep cs w⁻¹ v), ?_⟩
    simp [L, delta_apply, LinearEquiv.mul_apply, rep_simple, simpleAct_apply]
  have h₁ := Submodule.finrank_mono hr
  have h₂ := LinearMap.finrank_range_le L
  simp only [Module.finrank_self] at h₂
  exact h₁.trans h₂

-- The displacement of a Coxeter element is injective on the second coordinate space.
lemma coxeter_rank (cs : CoxeterSystem M W) {c : W} (hc : IsCoxeterElement cs c) :
    reflLength cs c ≤ rk (delta (rep cs) c) := by
  obtain ⟨l, hnod, hcover, rfl⟩ := hc
  let I := LinearMap.inr ℝ (B → ℝ) (B → ℝ)
  let d := delta (rep cs) (cs.wordProd l)
  have hz : ∀ z : B → ℝ, (d.comp I) z = 0 → z = 0 := by
    intro z h
    have hh : rep cs (cs.wordProd l) (0, z) = (0, z) := sub_eq_zero.mp h
    funext i
    have hi := word_fix cs hnod hh i (hcover i)
    simpa [coroot_apply] using hi
  have hinj : Function.Injective (d.comp I) := by
    intro x y he
    have hh : (d.comp I) (x - y) = 0 := by rw [map_sub, he, sub_self]
    exact sub_eq_zero.mp (hz _ hh)
  have hd : Module.finrank ℝ ↥(d.comp I).range = Fintype.card B := by
    rw [LinearMap.finrank_range_of_inj hinj]
    simp
  have hbound := Submodule.finrank_mono (LinearMap.range_comp_le_range I d)
  rw [hd] at hbound
  have he : l.toFinset = Finset.univ := by
    ext i
    simp [hcover i]
  have hlen : l.length = Fintype.card B := by
    rw [← List.toFinset_card_of_nodup hnod, he, Finset.card_univ]
  exact (length_word_le cs l).trans (hlen.symm ▸ hbound)

end Mo509371

theorem OMA.solution : type_of% @OMA.S_mo_509371.main := by
  intro B _ M W _ cs c hc
  classical
  exact Mo509371.abstract_result (Mo509371.rep cs) cs (Mo509371.faithful cs)
    (Mo509371.reflection_rank cs) (Mo509371.coxeter_rank cs hc)
