import OMAStatements.S_mo_506346
import Mathlib

namespace OMA.W3010.mo506346

open OMA.S_mo_506346
open scoped BigOperators ENNReal
open Topology

lemma chart_eq_iff {n : ℕ} (i j : Fin (n + 1)) (b c : Base n) (x y : ℝ) (u v : Circle) :
    chart i (b, x, u) = chart j (c, y, v) ↔
      b = c ∧ cuts b i = cuts b j ∧ y = x + (gapSum b j - gapSum b i) ∧ u = v := by
  unfold chart
  rw [Quotient.eq]
  change chartKey _ = chartKey _ ↔ _
  simp only [chartKey, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, h1, h2, h3⟩
    exact ⟨rfl, h1, by linarith, h3⟩
  · rintro ⟨rfl, h1, h2, h3⟩
    exact ⟨rfl, h1, by rw [h2]; ring, h3⟩

lemma gapSum_sub {n : ℕ} (b : Base n) (k : Fin n) :
    gapSum b k.succ - gapSum b k.castSucc = (b k).toReal := by
  unfold gapSum
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    have h1 : (l.castSucc < k.succ) ↔ (l.castSucc < k.castSucc) := by
      rw [Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
      constructor
      · intro h; exact lt_of_le_of_ne h hl
      · intro h; exact le_of_lt h
    by_cases h2 : l.castSucc < k.castSucc
    · simp [h2, h1.mpr h2]
    · simp [h2, mt h1.mp h2]
  · simp

lemma cuts_iff {n : ℕ} (b : Base n) (k : Fin n) :
    cuts b k.castSucc = cuts b k.succ ↔ b k ≠ ⊤ := by
  constructor
  · intro h hk
    have : k ∈ cuts b k.succ := ⟨by simp, hk⟩
    rw [← h] at this
    exact lt_irrefl _ this.1
  · intro hk
    ext l
    simp only [cuts, Set.mem_ofPred_eq, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_succ_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨le_of_lt h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨lt_of_le_of_ne h1 ?_, h2⟩
      rintro rfl
      exact hk h2

lemma cuts_eq_iff {n : ℕ} (c : Base n) (i j : Fin (n + 1)) :
    cuts c i = cuts c j ↔ ∀ l : Fin n, (l.castSucc < i ↔ l.castSucc < j) ∨ c l ≠ ⊤ := by
  constructor
  · intro h l
    by_cases hl : c l = ⊤
    · left
      have := congrArg (fun s => l ∈ s) h
      simp only [cuts, Set.mem_ofPred_eq, hl, and_true, eq_iff_iff] at this
      exact this
    · right; exact hl
  · intro h
    ext l
    simp only [cuts, Set.mem_ofPred_eq]
    rcases h l with h1 | h1
    · rw [h1]
    · constructor
      · rintro ⟨-, h2⟩; exact absurd h2 h1
      · rintro ⟨-, h2⟩; exact absurd h2 h1

lemma isOpen_G {n : ℕ} (i j : Fin (n + 1)) : IsOpen {c : Base n | cuts c i = cuts c j} := by
  have : {c : Base n | cuts c i = cuts c j} =
      ⋂ l : Fin n, {c : Base n | (l.castSucc < i ↔ l.castSucc < j) ∨ c l ≠ ⊤} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact cuts_eq_iff c i j
  rw [this]
  apply isOpen_iInter_of_finite
  intro l
  by_cases hP : (l.castSucc < i ↔ l.castSucc < j)
  · have : {c : Base n | (l.castSucc < i ↔ l.castSucc < j) ∨ c l ≠ ⊤} = Set.univ := by
      ext c; simp [hP]
    rw [this]; exact isOpen_univ
  · have : {c : Base n | (l.castSucc < i ↔ l.castSucc < j) ∨ c l ≠ ⊤} =
        (fun c : Base n => c l) ⁻¹' {⊤}ᶜ := by
      ext c; simp [hP]
    rw [this]
    exact isClosed_singleton.isOpen_compl.preimage (continuous_apply l)

lemma contOn_D {n : ℕ} (i j : Fin (n + 1)) :
    ContinuousOn (fun c : Base n => gapSum c j - gapSum c i)
      {c : Base n | cuts c i = cuts c j} := by
  have hfun : (fun c : Base n => gapSum c j - gapSum c i) = fun c => ∑ l : Fin n,
      ((if l.castSucc < j then (c l).toReal else 0) -
        (if l.castSucc < i then (c l).toReal else 0)) := by
    funext c
    unfold gapSum
    rw [← Finset.sum_sub_distrib]
  rw [hfun]
  apply continuousOn_finsetSum
  intro l _
  by_cases hP : (l.castSucc < i ↔ l.castSucc < j)
  · have : (fun c : Base n => (if l.castSucc < j then (c l).toReal else 0) -
        (if l.castSucc < i then (c l).toReal else 0)) = fun _ => 0 := by
      funext c
      by_cases h1 : l.castSucc < i
      · simp [h1, hP.mp h1]
      · simp [h1, mt hP.mpr h1]
    rw [this]
    exact continuousOn_const
  · have hne : ∀ c ∈ {c : Base n | cuts c i = cuts c j}, c l ≠ ⊤ := by
      intro c hc
      rcases (cuts_eq_iff c i j).mp hc l with h | h
      · exact absurd h hP
      · exact h
    have hcont : ContinuousOn (fun c : Base n => (c l).toReal)
        {c : Base n | cuts c i = cuts c j} :=
      ENNReal.continuousOn_toReal.comp (continuous_apply l).continuousOn
        (fun c hc => hne c hc)
    apply ContinuousOn.sub
    · by_cases h : l.castSucc < j
      · simpa [h] using hcont
      · simpa [h] using continuousOn_const
    · by_cases h : l.castSucc < i
      · simpa [h] using hcont
      · simpa [h] using continuousOn_const

lemma chart_inj {n : ℕ} (i : Fin (n + 1)) : Function.Injective (@chart n i) := by
  rintro ⟨b, x, u⟩ ⟨c, y, v⟩ h
  rw [chart_eq_iff] at h
  obtain ⟨rfl, -, h2, rfl⟩ := h
  simp only [sub_self, add_zero] at h2
  rw [h2]

lemma chart_cont {n : ℕ} (i : Fin (n + 1)) : Continuous (@chart n i) :=
  continuous_quotient_mk'.comp continuous_sigmaMk

lemma chart_open {n : ℕ} (i : Fin (n + 1)) : IsOpenMap (@chart n i) := by
  intro U hU
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage, isOpen_sigma_iff]
  intro j
  let G := {c : Base n | cuts c i = cuts c j}
  let Φ : Chart n → Chart n := fun q => (q.1, q.2.1 - (gapSum q.1 j - gapSum q.1 i), q.2.2)
  have hΦ : ContinuousOn Φ (G ×ˢ Set.univ) := by
    apply ContinuousOn.prodMk continuous_fst.continuousOn
    apply ContinuousOn.prodMk
    · apply ContinuousOn.sub (continuous_snd.fst).continuousOn
      exact (contOn_D i j).comp continuous_fst.continuousOn (fun q hq => hq.1)
    · exact (continuous_snd.snd).continuousOn
  convert hΦ.isOpen_inter_preimage ((isOpen_G i j).prod isOpen_univ) hU using 1
  · ext ⟨c, y, v⟩
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff, Set.mem_prod,
      Set.mem_univ, and_true]
    constructor
    · rintro ⟨⟨b, x, u⟩, hU', h⟩
      have h' : chart i (b, x, u) = chart j (c, y, v) := h
      rw [chart_eq_iff] at h'
      obtain ⟨rfl, h1, h2, rfl⟩ := h'
      refine ⟨h1, ?_⟩
      show (b, y - (gapSum b j - gapSum b i), u) ∈ U
      have : y - (gapSum b j - gapSum b i) = x := by rw [h2]; ring
      rw [this]
      exact hU'
    · rintro ⟨hG, hΦ⟩
      refine ⟨Φ (c, y, v), hΦ, ?_⟩
      show chart i (c, y - (gapSum c j - gapSum c i), v) = chart j (c, y, v)
      rw [chart_eq_iff]
      exact ⟨rfl, hG, by ring, rfl⟩

lemma chart_emb {n : ℕ} (i : Fin (n + 1)) : IsOpenEmbedding (@chart n i) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (chart_cont i) (chart_inj i) (chart_open i)

/-- The zero mark quotient is the circle. -/
noncomputable def zeroHomeo : ZeroTotal ≃ₜ Circle where
  toFun := Quotient.lift (fun p : Cylinder => p.2) (fun a b ⟨_, _, h⟩ => h)
  invFun u := Quotient.mk zeroSetoid (0, u)
  left_inv z := by
    induction z using Quotient.inductionOn with
    | h p =>
      apply Quotient.sound
      exact ⟨p.1, by simp, rfl⟩
  right_inv u := rfl
  continuous_toFun := Continuous.quotient_lift continuous_snd _
  continuous_invFun := continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)

lemma gapSum_zero (b : Base 0) (i : Fin 1) : gapSum b i = 0 := by
  simp [gapSum]

/-- The total space for one mark is the cylinder. -/
noncomputable def oneHomeo : Cylinder ≃ₜ Total 0 where
  toFun p := chart 0 ((fun k => Fin.elim0 k), p)
  invFun := Quotient.lift (fun q : Charts 0 => q.2.2) (fun a b h => by
    change chartKey a = chartKey b at h
    simp only [chartKey, Prod.mk.injEq, gapSum_zero, sub_zero] at h
    exact Prod.ext h.2.2.1 h.2.2.2)
  left_inv p := rfl
  right_inv z := by
    induction z using Quotient.inductionOn with
    | h q =>
      obtain ⟨i, b, p⟩ := q
      have hi : i = 0 := Fin.fin_one_eq_zero i
      have hb : b = fun k => Fin.elim0 k := funext fun k => Fin.elim0 k
      subst hi hb
      rfl
  continuous_toFun := (chart_cont 0).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := Continuous.quotient_lift
    (continuous_sigma fun _ => continuous_snd) _

theorem aux :
    (∃ e : ZeroTotal ≃ₜ Circle, ∀ p : Cylinder, e (Quotient.mk zeroSetoid p) = p.2) ∧
    (∃ e : Cylinder ≃ₜ Total 0, ∀ p : Cylinder, e p = chart 0 ((fun k => Fin.elim0 k), p)) ∧
    ∀ n : ℕ,
      Continuous (@project n) ∧
      (∀ i : Fin (n + 1), IsOpenEmbedding (@chart n i)) ∧
      (∀ z : Total n, ∃ (i : Fin (n + 1)) (p : Cylinder), z = chart i (project z, p)) ∧
      (∀ (i j : Fin (n + 1)) (b c : Base n) (x y : ℝ) (u v : Circle),
        chart i (b, x, u) = chart j (c, y, v) ↔
          b = c ∧ cuts b i = cuts b j ∧ y = x + (gapSum b j - gapSum b i) ∧ u = v) ∧
      (∀ (b : Base n) (k : Fin n),
        (cuts b k.castSucc = cuts b k.succ ↔ b k ≠ ⊤) ∧
        (b k ≠ ⊤ → ∀ (x : ℝ) (u : Circle),
          chart k.castSucc (b, x, u) = chart k.succ (b, x + (b k).toReal, u)) ∧
        (chart k.castSucc (b, 0, 1) = chart k.succ (b, 0, 1) ↔ b k = 0)) := by
  refine ⟨⟨zeroHomeo, fun p => rfl⟩, ⟨oneHomeo, fun p => rfl⟩, fun n => ⟨?_, chart_emb,
    ?_, chart_eq_iff, fun b k => ⟨cuts_iff b k, ?_, ?_⟩⟩⟩
  · exact Continuous.quotient_lift (continuous_sigma fun _ => continuous_fst) _
  · intro z
    induction z using Quotient.inductionOn with
    | h q =>
      obtain ⟨i, b, p⟩ := q
      exact ⟨i, p, rfl⟩
  · intro hk x u
    rw [chart_eq_iff]
    exact ⟨rfl, (cuts_iff b k).mpr hk, by rw [gapSum_sub], rfl⟩
  · rw [chart_eq_iff, gapSum_sub]
    constructor
    · rintro ⟨-, h1, h2, -⟩
      have hk := (cuts_iff b k).mp h1
      have : (b k).toReal = 0 := by linarith
      rcases ENNReal.toReal_eq_zero_iff _ |>.mp this with h | h
      · exact h
      · exact absurd h hk
    · intro h
      refine ⟨rfl, (cuts_iff b k).mpr (by simp [h]), by simp [h], rfl⟩

end OMA.W3010.mo506346

theorem OMA.solution : type_of% @OMA.S_mo_506346.main := OMA.W3010.mo506346.aux
