import OMAStatements.S_mo_108588

open OMA.S_mo_108588

namespace SG108588

noncomputable def ee (ω : ℂ) (x : ZMod 3) : ℂ := ω ^ x.val

lemma ee_zero (ω : ℂ) : ee ω 0 = 1 := by
  simp [ee]

section Hesse

variable {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
include hω

lemma ee_add (x y : ZMod 3) : ee ω (x + y) = ee ω x * ee ω y := by
  unfold ee
  rw [ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ hω.pow_eq_one).symm

lemma ee_cube (x : ZMod 3) : (ee ω x) ^ 3 = 1 := by
  unfold ee
  rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]

lemma ee_inj (x y : ZMod 3) (h : ee ω x = ee ω y) : x = y := by
  unfold ee at h
  have h1 := hω.pow_inj (ZMod.val_lt x) (ZMod.val_lt y) h
  exact ZMod.val_injective 3 h1

lemma ee_ne_zero (x : ZMod 3) : ee ω x ≠ 0 := by
  intro h
  have := ee_cube hω x
  rw [h] at this
  norm_num at this

lemma ee_ne1 (x : ZMod 3) : 2 - 3 * ee ω x ≠ 0 := by
  intro h
  have h1 : ee ω x = 2 / 3 := by linear_combination (-1 / 3 : ℂ) * h
  have := ee_cube hω x
  rw [h1] at this
  norm_num at this

lemma ee_ne2 (x : ZMod 3) : 3 - ee ω x ≠ 0 := by
  intro h
  have h1 : ee ω x = 3 := by linear_combination (-1 : ℂ) * h
  have := ee_cube hω x
  rw [h1] at this
  norm_num at this

lemma ee_ne3 (x : ZMod 3) : 1 - 2 * ee ω x ≠ 0 := by
  intro h
  have h1 : ee ω x = 1 / 2 := by linear_combination (-1 / 2 : ℂ) * h
  have := ee_cube hω x
  rw [h1] at this
  norm_num at this

end Hesse

noncomputable def Pt (ω : ℂ) (a : ZMod 3) : ℂ × ℂ := (0, 1 / (2 - 3 * ee ω a))
noncomputable def Qt (ω : ℂ) (b : ZMod 3) : ℂ × ℂ := (-(ee ω b) / (3 - ee ω b), 0)
noncomputable def Rt (ω : ℂ) (c : ZMod 3) : ℂ × ℂ :=
  (1 / (1 - 2 * ee ω c), -(ee ω c) / (1 - 2 * ee ω c))

section Lines

variable {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
include hω

lemma onP (α β γ : ℂ) (a : ZMod 3) :
    α * (Pt ω a).1 + β * (Pt ω a).2 = γ ↔ (β - 2 * γ) - (-3 * γ) * ee ω a = 0 := by
  have hl := ee_ne1 hω a
  simp only [Pt, mul_zero, zero_add]
  rw [mul_one_div, div_eq_iff hl]
  constructor <;> intro h <;> linear_combination h

lemma onQ (α β γ : ℂ) (b : ZMod 3) :
    α * (Qt ω b).1 + β * (Qt ω b).2 = γ ↔ -(α - γ) * ee ω b + (-3 * γ) = 0 := by
  have hl := ee_ne2 hω b
  simp only [Qt, mul_zero, add_zero]
  rw [mul_div_assoc', div_eq_iff hl]
  constructor <;> intro h <;> linear_combination h

lemma onR (α β γ : ℂ) (c : ZMod 3) :
    α * (Rt ω c).1 + β * (Rt ω c).2 = γ ↔ (α - γ) - (β - 2 * γ) * ee ω c = 0 := by
  have hl := ee_ne3 hω c
  simp only [Rt]
  rw [mul_one_div, mul_div_assoc', ← add_div, div_eq_iff hl]
  constructor <;> intro h <;> linear_combination h

lemma P2 (m2 m3 : ℂ) (a b : ZMod 3) (hab : a ≠ b) (ha : m2 - m3 * ee ω a = 0)
    (hb : m2 - m3 * ee ω b = 0) : m2 = 0 ∧ m3 = 0 := by
  have hne : ee ω a - ee ω b ≠ 0 := sub_ne_zero.mpr (fun h => hab (ee_inj hω a b h))
  have h3 : m3 = 0 := by
    have : m3 * (ee ω a - ee ω b) = 0 := by linear_combination hb - ha
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hne
  have h2 : m2 = 0 := by rw [h3] at ha; simpa using ha
  exact ⟨h2, h3⟩

lemma cPP (m2 m3 : ℂ) (a b c : ZMod 3) (hab : a ≠ b) (ha : m2 - m3 * ee ω a = 0)
    (hb : m2 - m3 * ee ω b = 0) : m2 - m3 * ee ω c = 0 := by
  have hne : ee ω a - ee ω b ≠ 0 := sub_ne_zero.mpr (fun h => hab (ee_inj hω a b h))
  have h3 : m3 = 0 := by
    have : m3 * (ee ω a - ee ω b) = 0 := by linear_combination hb - ha
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hne
  have h2 : m2 = 0 := by rw [h3] at ha; simpa using ha
  rw [h2, h3]; simp

lemma cQQ (m1 m3 : ℂ) (a b c : ZMod 3) (hab : a ≠ b) (ha : -m1 * ee ω a + m3 = 0)
    (hb : -m1 * ee ω b + m3 = 0) : -m1 * ee ω c + m3 = 0 := by
  have hne : ee ω a - ee ω b ≠ 0 := sub_ne_zero.mpr (fun h => hab (ee_inj hω a b h))
  have h1 : m1 = 0 := by
    have : m1 * (ee ω a - ee ω b) = 0 := by linear_combination hb - ha
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hne
  have h3 : m3 = 0 := by rw [h1] at ha; simpa using ha
  rw [h1, h3]; simp

lemma cRR (m1 m2 : ℂ) (a b c : ZMod 3) (hab : a ≠ b) (ha : m1 - m2 * ee ω a = 0)
    (hb : m1 - m2 * ee ω b = 0) : m1 - m2 * ee ω c = 0 := by
  have hne : ee ω a - ee ω b ≠ 0 := sub_ne_zero.mpr (fun h => hab (ee_inj hω a b h))
  have h2 : m2 = 0 := by
    have : m2 * (ee ω a - ee ω b) = 0 := by linear_combination hb - ha
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hne
  have h1 : m1 = 0 := by rw [h2] at ha; simpa using ha
  rw [h1, h2]; simp

lemma prod3 (a b c : ZMod 3) (h : a + b + c = 0) : ee ω a * ee ω b * ee ω c = 1 := by
  rw [← ee_add hω, ← ee_add hω, h, ee_zero ω]

lemma cPQ (m1 m2 m3 : ℂ) (a b c : ZMod 3) (hs : a + b + c = 0)
    (ha : m2 - m3 * ee ω a = 0) (hb : -m1 * ee ω b + m3 = 0) : m1 - m2 * ee ω c = 0 := by
  have hp := prod3 hω a b c hs
  linear_combination (-(ee ω c)) * ha - (ee ω c * ee ω a) * hb - m1 * hp

lemma cPR (m1 m2 m3 : ℂ) (a b c : ZMod 3) (hs : a + b + c = 0)
    (ha : m2 - m3 * ee ω a = 0) (hc : m1 - m2 * ee ω c = 0) : -m1 * ee ω b + m3 = 0 := by
  have hp := prod3 hω a b c hs
  linear_combination (-(ee ω b)) * hc - (ee ω b * ee ω c) * ha - m3 * hp

lemma cQR (m1 m2 m3 : ℂ) (a b c : ZMod 3) (hs : a + b + c = 0)
    (hb : -m1 * ee ω b + m3 = 0) (hc : m1 - m2 * ee ω c = 0) : m2 - m3 * ee ω a = 0 := by
  have hp := prod3 hω a b c hs
  linear_combination (-(ee ω a)) * hb - (ee ω a * ee ω b) * hc - m2 * hp

lemma Pt_inj (a b : ZMod 3) (h : Pt ω a = Pt ω b) : a = b := by
  have h2 := congrArg Prod.snd h
  simp only [Pt] at h2
  rw [div_eq_div_iff (ee_ne1 hω a) (ee_ne1 hω b)] at h2
  exact ee_inj hω a b (by linear_combination (1 / 3 : ℂ) * h2)

lemma Qt_inj (a b : ZMod 3) (h : Qt ω a = Qt ω b) : a = b := by
  have h2 := congrArg Prod.fst h
  simp only [Qt] at h2
  rw [div_eq_div_iff (ee_ne2 hω a) (ee_ne2 hω b)] at h2
  exact ee_inj hω a b (by linear_combination (-1 / 3 : ℂ) * h2)

lemma Rt_inj (a b : ZMod 3) (h : Rt ω a = Rt ω b) : a = b := by
  have h2 := congrArg Prod.fst h
  simp only [Rt] at h2
  rw [div_eq_div_iff (ee_ne3 hω a) (ee_ne3 hω b)] at h2
  exact ee_inj hω a b (by linear_combination (1 / 2 : ℂ) * h2)

lemma PQ_ne (a b : ZMod 3) : Pt ω a ≠ Qt ω b := by
  intro h
  have h2 := congrArg Prod.snd h
  simp only [Pt, Qt] at h2
  exact one_div_ne_zero (ee_ne1 hω a) h2

lemma PR_ne (a b : ZMod 3) : Pt ω a ≠ Rt ω b := by
  intro h
  have h2 := congrArg Prod.fst h
  simp only [Pt, Rt] at h2
  exact one_div_ne_zero (ee_ne3 hω b) h2.symm

lemma QR_ne (a b : ZMod 3) : Qt ω a ≠ Rt ω b := by
  intro h
  have h2 := congrArg Prod.snd h
  simp only [Qt, Rt] at h2
  exact div_ne_zero (neg_ne_zero.mpr (ee_ne_zero hω b)) (ee_ne3 hω b) h2.symm

end Lines


section Main

variable {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
include hω

open Classical in
noncomputable def HS (ω : ℂ) : Finset (ℂ × ℂ) :=
  (Finset.univ.image (Pt ω)) ∪ (Finset.univ.image (Qt ω)) ∪ (Finset.univ.image (Rt ω))

omit hω in
lemma mem_HS (z : ℂ × ℂ) :
    z ∈ HS ω ↔ (∃ a, Pt ω a = z) ∨ (∃ b, Qt ω b = z) ∨ ∃ c, Rt ω c = z := by
  classical
  simp [HS]

lemma card_HS : (HS ω).card = 9 := by
  classical
  unfold HS
  have hP : (Finset.univ.image (Pt ω)).card = 3 := by
    rw [Finset.card_image_of_injective _ (fun a b h => Pt_inj hω a b h)]; simp
  have hQ : (Finset.univ.image (Qt ω)).card = 3 := by
    rw [Finset.card_image_of_injective _ (fun a b h => Qt_inj hω a b h)]; simp
  have hR : (Finset.univ.image (Rt ω)).card = 3 := by
    rw [Finset.card_image_of_injective _ (fun a b h => Rt_inj hω a b h)]; simp
  have d1 : Disjoint (Finset.univ.image (Pt ω)) (Finset.univ.image (Qt ω)) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hz hz'
    obtain ⟨a, rfl⟩ := hz
    obtain ⟨b, hb⟩ := hz'
    exact PQ_ne hω a b hb.symm
  have d2 : Disjoint (Finset.univ.image (Pt ω) ∪ Finset.univ.image (Qt ω))
      (Finset.univ.image (Rt ω)) := by
    rw [Finset.disjoint_union_left]
    constructor
    · rw [Finset.disjoint_left]
      intro z hz hz'
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hz hz'
      obtain ⟨a, rfl⟩ := hz
      obtain ⟨b, hb⟩ := hz'
      exact PR_ne hω a b hb.symm
    · rw [Finset.disjoint_left]
      intro z hz hz'
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hz hz'
      obtain ⟨a, rfl⟩ := hz
      obtain ⟨b, hb⟩ := hz'
      exact QR_ne hω a b hb.symm
  rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, hP, hQ, hR]

lemma not_coll : ¬ ∃ α β γ : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ ∀ z ∈ HS ω, α * z.1 + β * z.2 = γ := by
  rintro ⟨α, β, γ, hnd, h⟩
  have hP : ∀ a, (β - 2 * γ) - (-3 * γ) * ee ω a = 0 := fun a =>
    (onP hω α β γ a).mp (h _ ((mem_HS _).mpr (Or.inl ⟨a, rfl⟩)))
  have hQ : ∀ b, -(α - γ) * ee ω b + (-3 * γ) = 0 := fun b =>
    (onQ hω α β γ b).mp (h _ ((mem_HS _).mpr (Or.inr (Or.inl ⟨b, rfl⟩))))
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  obtain ⟨h2, h3⟩ := P2 hω _ _ 0 1 h01 (hP 0) (hP 1)
  have hγ : γ = 0 := by linear_combination (-1 / 3 : ℂ) * h3
  have hβ : β = 0 := by rw [hγ] at h2; simpa using h2
  have hq0 := hQ 0
  rw [hγ, ee_zero] at hq0
  have hα : α = 0 := by simpa using hq0
  rcases hnd with h | h
  · exact h hα
  · exact h hβ

omit hω in
lemma third_idx (a b : ZMod 3) (h : a ≠ b) : -(a + b) ≠ a ∧ -(a + b) ≠ b := by
  revert a b; decide

lemma third (α β γ : ℂ) (x y : ℂ × ℂ) (hx : x ∈ HS ω) (hy : y ∈ HS ω)
    (hxL : α * x.1 + β * x.2 = γ) (hyL : α * y.1 + β * y.2 = γ) (hxy : x ≠ y) :
    ∃ z, z ∈ HS ω ∧ α * z.1 + β * z.2 = γ ∧ z ≠ x ∧ z ≠ y := by
  rcases (mem_HS x).mp hx with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases (mem_HS y).mp hy with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
  · -- P P
    have hab : a ≠ b := fun h => hxy (by rw [h])
    have ha := (onP hω α β γ a).mp hxL
    have hb := (onP hω α β γ b).mp hyL
    obtain ⟨h1, h2⟩ := third_idx a b hab
    refine ⟨Pt ω (-(a + b)), (mem_HS _).mpr (Or.inl ⟨_, rfl⟩), ?_, ?_, ?_⟩
    · exact (onP hω α β γ _).mpr (cPP hω _ _ a b _ hab ha hb)
    · exact fun h => h1 (Pt_inj hω _ _ h)
    · exact fun h => h2 (Pt_inj hω _ _ h)
  · -- P Q
    have ha := (onP hω α β γ a).mp hxL
    have hb := (onQ hω α β γ b).mp hyL
    refine ⟨Rt ω (-(a + b)), (mem_HS _).mpr (Or.inr (Or.inr ⟨_, rfl⟩)), ?_, ?_, ?_⟩
    · exact (onR hω α β γ _).mpr (cPQ hω _ _ _ a b _ (by ring) ha hb)
    · exact fun h => PR_ne hω a _ h.symm
    · exact fun h => QR_ne hω b _ h.symm
  · -- P R
    have ha := (onP hω α β γ a).mp hxL
    have hc := (onR hω α β γ b).mp hyL
    refine ⟨Qt ω (-(a + b)), (mem_HS _).mpr (Or.inr (Or.inl ⟨_, rfl⟩)), ?_, ?_, ?_⟩
    · exact (onQ hω α β γ _).mpr (cPR hω _ _ _ a _ b (by ring) ha hc)
    · exact fun h => PQ_ne hω a _ h.symm
    · exact fun h => QR_ne hω _ b h
  · -- Q P
    have ha := (onQ hω α β γ a).mp hxL
    have hb := (onP hω α β γ b).mp hyL
    refine ⟨Rt ω (-(b + a)), (mem_HS _).mpr (Or.inr (Or.inr ⟨_, rfl⟩)), ?_, ?_, ?_⟩
    · exact (onR hω α β γ _).mpr (cPQ hω _ _ _ b a _ (by ring) hb ha)
    · exact fun h => QR_ne hω a _ h.symm
    · exact fun h => PR_ne hω b _ h.symm
  · -- Q Q
    have hab : a ≠ b := fun h => hxy (by rw [h])
    have ha := (onQ hω α β γ a).mp hxL
    have hb := (onQ hω α β γ b).mp hyL
    obtain ⟨h1, h2⟩ := third_idx a b hab
    refine ⟨Qt ω (-(a + b)), (mem_HS _).mpr (Or.inr (Or.inl ⟨_, rfl⟩)), ?_, ?_, ?_⟩
    · exact (onQ hω α β γ _).mpr (cQQ hω _ _ a b _ hab ha hb)
    · exact fun h => h1 (Qt_inj hω _ _ h)
    · exact fun h => h2 (Qt_inj hω _ _ h)
  · -- Q R
    have hb := (onQ hω α β γ a).mp hxL
    have hc := (onR hω α β γ b).mp hyL
    refine ⟨Pt ω (-(a + b)), (mem_HS _).mpr (Or.inl ⟨_, rfl⟩), ?_, ?_, ?_⟩
    · exact (onP hω α β γ _).mpr (cQR hω _ _ _ _ a b (by ring) hb hc)
    · exact fun h => PQ_ne hω _ a h
    · exact fun h => PR_ne hω _ b h
  · -- R P
    have hc := (onR hω α β γ a).mp hxL
    have ha := (onP hω α β γ b).mp hyL
    refine ⟨Qt ω (-(b + a)), (mem_HS _).mpr (Or.inr (Or.inl ⟨_, rfl⟩)), ?_, ?_, ?_⟩
    · exact (onQ hω α β γ _).mpr (cPR hω _ _ _ b _ a (by ring) ha hc)
    · exact fun h => QR_ne hω _ a h
    · exact fun h => PQ_ne hω b _ h.symm
  · -- R Q
    have hc := (onR hω α β γ a).mp hxL
    have hb := (onQ hω α β γ b).mp hyL
    refine ⟨Pt ω (-(b + a)), (mem_HS _).mpr (Or.inl ⟨_, rfl⟩), ?_, ?_, ?_⟩
    · exact (onP hω α β γ _).mpr (cQR hω _ _ _ _ b a (by ring) hb hc)
    · exact fun h => PR_ne hω _ a h
    · exact fun h => PQ_ne hω _ b h
  · -- R R
    have hab : a ≠ b := fun h => hxy (by rw [h])
    have ha := (onR hω α β γ a).mp hxL
    have hb := (onR hω α β γ b).mp hyL
    obtain ⟨h1, h2⟩ := third_idx a b hab
    refine ⟨Rt ω (-(a + b)), (mem_HS _).mpr (Or.inr (Or.inr ⟨_, rfl⟩)), ?_, ?_, ?_⟩
    · exact (onR hω α β γ _).mpr (cRR hω _ _ a b _ hab ha hb)
    · exact fun h => h1 (Rt_inj hω _ _ h)
    · exact fun h => h2 (Rt_inj hω _ _ h)

lemma no_ord (α β γ : ℂ) :
    {z : ℂ × ℂ | z ∈ HS ω ∧ α * z.1 + β * z.2 = γ}.ncard ≠ 2 := by
  intro h2
  obtain ⟨x, y, hxy, hset⟩ := Set.ncard_eq_two.mp h2
  have hx : x ∈ {z : ℂ × ℂ | z ∈ HS ω ∧ α * z.1 + β * z.2 = γ} := by rw [hset]; simp
  have hy : y ∈ {z : ℂ × ℂ | z ∈ HS ω ∧ α * z.1 + β * z.2 = γ} := by rw [hset]; simp
  obtain ⟨z, hzS, hzL, hzx, hzy⟩ := third hω α β γ x y hx.1 hy.1 hx.2 hy.2 hxy
  have hz : z ∈ {z : ℂ × ℂ | z ∈ HS ω ∧ α * z.1 + β * z.2 = γ} := ⟨hzS, hzL⟩
  rw [hset] at hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with h | h
  · exact hzx h
  · exact hzy h

end Main

section Real

noncomputable def cr (y z x : ℝ × ℝ) : ℝ :=
  (z.1 - y.1) * (x.2 - y.2) - (z.2 - y.2) * (x.1 - y.1)

noncomputable def DD (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  cr t.2.1 t.2.2 t.1 ^ 2 / ((t.2.2.1 - t.2.1.1) ^ 2 + (t.2.2.2 - t.2.1.2) ^ 2)

lemma pick (P : ℝ → Prop) (x y z : ℝ) (hx : P x) (hy : P y) (hz : P z)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ∃ α β, P α ∧ P β ∧ 0 ≤ α * β ∧ α ^ 2 < β ^ 2 := by
  have pair : ∀ a b : ℝ, P a → P b → a ≠ b → 0 ≤ a * b →
      ∃ α β, P α ∧ P β ∧ 0 ≤ α * β ∧ α ^ 2 < β ^ 2 := by
    intro a b ha hb hab hp
    have hne : a ^ 2 ≠ b ^ 2 := by
      intro h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h1 | h1
      · exact hab h1
      · subst h1
        have h0 : b ^ 2 = 0 := by nlinarith [sq_nonneg b]
        have hb0 : b = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h0
        apply hab
        rw [hb0]; simp
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, ha, hb, hp, h⟩
    · exact ⟨b, a, hb, ha, by linarith [mul_comm a b], h⟩
  rcases le_or_gt 0 x with hx0 | hx0 <;> rcases le_or_gt 0 y with hy0 | hy0 <;>
    rcases le_or_gt 0 z with hz0 | hz0 <;>
    first
    | exact pair x y hx hy hxy (by nlinarith)
    | exact pair y z hy hz hyz (by nlinarith)
    | exact pair x z hx hz hxz (by nlinarith)

lemma aux_sq (α β : ℝ) (hp : 0 ≤ α * β) (hl : α ^ 2 < β ^ 2) : α ^ 2 ≤ α * β := by
  rcases lt_trichotomy α 0 with h | h | h
  · have hb : β ≤ 0 := by
      by_contra hc
      push Not at hc
      nlinarith
    have hba : β < α := by nlinarith
    nlinarith
  · subst h; simp
  · have hb : 0 ≤ β := by
      by_contra hc
      push Not at hc
      nlinarith
    have hba : α < β := by nlinarith
    nlinarith

lemma key (q1 q2 u1 u2 p1 p2 tA tB : ℝ) (hU : 0 < u1 ^ 2 + u2 ^ 2)
    (hh : u1 * (p2 - q2) - u2 * (p1 - q1) ≠ 0)
    (hprod : 0 ≤ ((q1 - p1) * u1 + (q2 - p2) * u2 + tA * (u1 ^ 2 + u2 ^ 2)) *
        ((q1 - p1) * u1 + (q2 - p2) * u2 + tB * (u1 ^ 2 + u2 ^ 2)))
    (hlt : ((q1 - p1) * u1 + (q2 - p2) * u2 + tA * (u1 ^ 2 + u2 ^ 2)) ^ 2 <
        ((q1 - p1) * u1 + (q2 - p2) * u2 + tB * (u1 ^ 2 + u2 ^ 2)) ^ 2) :
    DD ((q1 + tA * u1, q2 + tA * u2), (p1, p2), (q1 + tB * u1, q2 + tB * u2)) <
      (u1 * (p2 - q2) - u2 * (p1 - q1)) ^ 2 / (u1 ^ 2 + u2 ^ 2) := by
  have e : DD ((q1 + tA * u1, q2 + tA * u2), (p1, p2), (q1 + tB * u1, q2 + tB * u2)) =
      ((q1 + tB * u1 - p1) * (q2 + tA * u2 - p2) - (q2 + tB * u2 - p2) * (q1 + tA * u1 - p1)) ^ 2 /
        ((q1 + tB * u1 - p1) ^ 2 + (q2 + tB * u2 - p2) ^ 2) := rfl
  rw [e]
  obtain ⟨U, hUdef⟩ : ∃ U, U = u1 ^ 2 + u2 ^ 2 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (q1 - p1) * u1 + (q2 - p2) * u2 := ⟨_, rfl⟩
  obtain ⟨h, hhd⟩ : ∃ h, h = u1 * (p2 - q2) - u2 * (p1 - q1) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = (q1 + tB * u1 - p1) ^ 2 + (q2 + tB * u2 - p2) ^ 2 := ⟨_, rfl⟩
  have hcross : (q1 + tB * u1 - p1) * (q2 + tA * u2 - p2) -
      (q2 + tB * u2 - p2) * (q1 + tA * u1 - p1) = (tA - tB) * h := by
    rw [hhd]; ring
  have hUW : U * W = (m + tB * U) ^ 2 + h ^ 2 := by
    rw [hUdef, hm, hhd, hW]; ring
  rw [← hUdef] at hU hprod hlt ⊢
  rw [← hm] at hprod hlt
  rw [← hhd] at hh ⊢
  rw [← hW, hcross]
  have hhpos : 0 < h ^ 2 := by positivity
  have hWpos : 0 < W := by
    by_contra hneg
    push Not at hneg
    have h1 : 0 < U * W := by rw [hUW]; positivity
    have h2 := mul_nonpos_of_nonneg_of_nonpos hU.le hneg
    linarith
  rw [div_lt_div_iff₀ hWpos hU]
  have hα2 := aux_sq _ _ hprod hlt
  have hneg : (m + tA * U) ^ 2 - 2 * (m + tA * U) * (m + tB * U) - h ^ 2 < 0 := by
    nlinarith
  have e2 : U * ((tA - tB) ^ 2 * U - W) =
      (m + tA * U) ^ 2 - 2 * (m + tA * U) * (m + tB * U) - h ^ 2 := by
    have : U * ((tA - tB) ^ 2 * U - W) = (tA - tB) ^ 2 * U ^ 2 - U * W := by ring
    rw [this, hUW]; ring
  have h3 : (tA - tB) ^ 2 * U < W := by
    by_contra hge
    push Not at hge
    have := mul_nonneg hU.le (sub_nonneg.mpr hge)
    linarith
  have h5 := mul_lt_mul_of_pos_left h3 hhpos
  calc ((tA - tB) * h) ^ 2 * U = h ^ 2 * ((tA - tB) ^ 2 * U) := by ring
    _ < h ^ 2 * W := h5

lemma sg_real (S : Finset (ℝ × ℝ))
    (hS : ¬ ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ z ∈ S, a * z.1 + b * z.2 = c) :
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      {z : ℝ × ℝ | z ∈ S ∧ a * z.1 + b * z.2 = c}.ncard = 2 := by
  classical
  by_contra hno
  push Not at hno
  have hA : ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, q ≠ r ∧ cr q r p ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hS
    by_cases hall : ∀ z ∈ S, ∀ w ∈ S, z = w
    · by_cases hne : S.Nonempty
      · obtain ⟨z0, hz0⟩ := hne
        exact ⟨1, 0, z0.1, Or.inl one_ne_zero, fun z hz => by rw [hall z hz z0 hz0]; simp⟩
      · exact ⟨1, 0, 0, Or.inl one_ne_zero, fun z hz => absurd ⟨z, hz⟩ hne⟩
    · push Not at hall
      obtain ⟨q, hq, r, hr, hqr⟩ := hall
      refine ⟨-(r.2 - q.2), r.1 - q.1, -(r.2 - q.2) * q.1 + (r.1 - q.1) * q.2, ?_, ?_⟩
      · by_contra hz
        push Not at hz
        apply hqr
        exact Prod.ext (by linarith [hz.1, hz.2]) (by linarith [hz.1, hz.2])
      · intro z hz
        have := hcon z hz q hq r hr hqr
        unfold cr at this
        linear_combination this
  obtain ⟨p0, hp0, q0, hq0, r0, hr0, hq0r0, hcr0⟩ := hA
  let T : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    (S ×ˢ S ×ˢ S).filter (fun t => t.2.1 ≠ t.2.2 ∧ cr t.2.1 t.2.2 t.1 ≠ 0)
  have hTne : T.Nonempty := ⟨(p0, q0, r0), by simp [T, hp0, hq0, hr0, hq0r0, hcr0]⟩
  obtain ⟨⟨p, q, r⟩, hmem, hmin⟩ := T.exists_min_image DD hTne
  simp only [T, Finset.mem_filter, Finset.mem_product] at hmem
  obtain ⟨⟨hp, hq, hr⟩, hqr, hpqr⟩ := hmem
  obtain ⟨u1, hu1⟩ : ∃ u1, u1 = r.1 - q.1 := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ u2, u2 = r.2 - q.2 := ⟨_, rfl⟩
  have hnz : u1 ≠ 0 ∨ u2 ≠ 0 := by
    by_contra hz
    push Not at hz
    apply hqr
    exact Prod.ext (by linarith [hz.1]) (by linarith [hz.2])
  have hU : 0 < u1 ^ 2 + u2 ^ 2 := by
    rcases hnz with h | h
    · positivity
    · positivity
  have hh : u1 * (p.2 - q.2) - u2 * (p.1 - q.1) ≠ 0 := by
    rw [hu1, hu2]; exact hpqr
  have hL := hno (-u2) u1 (-u2 * q.1 + u1 * q.2) (by
    rcases hnz with h | h
    · exact Or.inr h
    · exact Or.inl (neg_ne_zero.mpr h))
  have hs : ∃ s ∈ S, -u2 * s.1 + u1 * s.2 = -u2 * q.1 + u1 * q.2 ∧ s ≠ q ∧ s ≠ r := by
    by_contra hcon
    push Not at hcon
    apply hL
    have hset : {z : ℝ × ℝ | z ∈ S ∧ -u2 * z.1 + u1 * z.2 = -u2 * q.1 + u1 * q.2} = {q, r} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hzS, hzL⟩
        by_cases hzq : z = q
        · exact Or.inl hzq
        · exact Or.inr (hcon z hzS hzL hzq)
      · rintro (h | h)
        · rw [h]; exact ⟨hq, rfl⟩
        · rw [h]; exact ⟨hr, by rw [hu1, hu2]; ring⟩
    rw [hset]
    exact Set.ncard_pair hqr
  obtain ⟨s, hsS, hsL, hsq, hsr⟩ := hs
  have hcr : u1 * (s.2 - q.2) - u2 * (s.1 - q.1) = 0 := by linear_combination hsL
  obtain ⟨ts, hts1, hts2⟩ : ∃ ts : ℝ, s.1 = q.1 + ts * u1 ∧ s.2 = q.2 + ts * u2 := by
    refine ⟨((s.1 - q.1) * u1 + (s.2 - q.2) * u2) / (u1 ^ 2 + u2 ^ 2), ?_, ?_⟩
    · have e1 : (s.1 - q.1) * (u1 ^ 2 + u2 ^ 2) = ((s.1 - q.1) * u1 + (s.2 - q.2) * u2) * u1 := by
        linear_combination (-u2) * hcr
      have : s.1 - q.1 = ((s.1 - q.1) * u1 + (s.2 - q.2) * u2) / (u1 ^ 2 + u2 ^ 2) * u1 := by
        rw [div_mul_eq_mul_div, eq_div_iff hU.ne']; exact e1
      linarith
    · have e1 : (s.2 - q.2) * (u1 ^ 2 + u2 ^ 2) = ((s.1 - q.1) * u1 + (s.2 - q.2) * u2) * u2 := by
        linear_combination u1 * hcr
      have : s.2 - q.2 = ((s.1 - q.1) * u1 + (s.2 - q.2) * u2) / (u1 ^ 2 + u2 ^ 2) * u2 := by
        rw [div_mul_eq_mul_div, eq_div_iff hU.ne']; exact e1
      linarith
  have hts0 : ts ≠ 0 := by
    intro h0
    apply hsq
    exact Prod.ext (by rw [hts1, h0]; ring) (by rw [hts2, h0]; ring)
  have hts1' : ts ≠ 1 := by
    intro h0
    apply hsr
    exact Prod.ext (by rw [hts1, h0]; linarith) (by rw [hts2, h0]; linarith)
  have hmem0 : (q.1 + 0 * u1, q.2 + 0 * u2) ∈ S := by simpa using hq
  have hmem1 : (q.1 + 1 * u1, q.2 + 1 * u2) ∈ S := by
    have : (q.1 + 1 * u1, q.2 + 1 * u2) = r :=
      Prod.ext (by dsimp; linarith) (by dsimp; linarith)
    rw [this]; exact hr
  have hmems : (q.1 + ts * u1, q.2 + ts * u2) ∈ S := by
    have : (q.1 + ts * u1, q.2 + ts * u2) = s :=
      Prod.ext (by dsimp; linarith) (by dsimp; linarith)
    rw [this]; exact hsS
  obtain ⟨α, β, ⟨tA, hαA, hSA⟩, ⟨tB, hβB, hSB⟩, hprod, hlt⟩ :=
    pick (fun v => ∃ t : ℝ, (q.1 - p.1) * u1 + (q.2 - p.2) * u2 + t * (u1 ^ 2 + u2 ^ 2) = v ∧
        (q.1 + t * u1, q.2 + t * u2) ∈ S)
      ((q.1 - p.1) * u1 + (q.2 - p.2) * u2 + 0 * (u1 ^ 2 + u2 ^ 2))
      ((q.1 - p.1) * u1 + (q.2 - p.2) * u2 + 1 * (u1 ^ 2 + u2 ^ 2))
      ((q.1 - p.1) * u1 + (q.2 - p.2) * u2 + ts * (u1 ^ 2 + u2 ^ 2))
      ⟨0, rfl, hmem0⟩ ⟨1, rfl, hmem1⟩ ⟨ts, rfl, hmems⟩
      (by intro h; apply hU.ne'; linarith)
      (by
        intro h
        apply hts1'
        have h' : (1 - ts) * (u1 ^ 2 + u2 ^ 2) = 0 := by linarith
        rcases mul_eq_zero.mp h' with h'' | h''
        · linarith
        · exact absurd h'' hU.ne')
      (by
        intro h
        apply hts0
        have h' : ts * (u1 ^ 2 + u2 ^ 2) = 0 := by linarith
        rcases mul_eq_zero.mp h' with h'' | h''
        · exact h''
        · exact absurd h'' hU.ne')
  subst hαA hβB
  have hk := key q.1 q.2 u1 u2 p.1 p.2 tA tB hU hh hprod hlt
  have htne : tA ≠ tB := by
    rintro rfl
    exact lt_irrefl _ hlt
  have hpB : p ≠ (q.1 + tB * u1, q.2 + tB * u2) := by
    intro h
    apply hh
    have h1 : p.1 = q.1 + tB * u1 := congrArg Prod.fst h
    have h2 : p.2 = q.2 + tB * u2 := congrArg Prod.snd h
    rw [h1, h2]; ring
  have hcAB : cr p (q.1 + tB * u1, q.2 + tB * u2) (q.1 + tA * u1, q.2 + tA * u2) ≠ 0 := by
    have : cr p (q.1 + tB * u1, q.2 + tB * u2) (q.1 + tA * u1, q.2 + tA * u2) =
        (tA - tB) * (u1 * (p.2 - q.2) - u2 * (p.1 - q.1)) := by
      unfold cr; dsimp only; ring
    rw [this]
    exact mul_ne_zero (sub_ne_zero.mpr htne) hh
  have hmemT : ((q.1 + tA * u1, q.2 + tA * u2), p, (q.1 + tB * u1, q.2 + tB * u2)) ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hSA, hp, hSB⟩, hpB, hcAB⟩
  have hle := hmin _ hmemT
  have h2 : DD (p, q, r) = (u1 * (p.2 - q.2) - u2 * (p.1 - q.1)) ^ 2 / (u1 ^ 2 + u2 ^ 2) := by
    simp only [DD, cr]
    rw [hu1, hu2]
  have h3 : DD ((q.1 + tA * u1, q.2 + tA * u2), p, (q.1 + tB * u1, q.2 + tB * u2)) =
      DD ((q.1 + tA * u1, q.2 + tA * u2), (p.1, p.2), (q.1 + tB * u1, q.2 + tB * u2)) := rfl
  linarith

end Real

end SG108588

theorem OMA.solution : type_of% @OMA.S_mo_108588.main := by
  refine ⟨fun S hS => SG108588.sg_real S hS, ?_⟩
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω 3 :=
    ⟨_, Complex.isPrimitiveRoot_exp 3 (by norm_num)⟩
  exact ⟨SG108588.HS ω, SG108588.card_HS hω, SG108588.not_coll hω,
    fun α β γ _ => SG108588.no_ord hω α β γ⟩
