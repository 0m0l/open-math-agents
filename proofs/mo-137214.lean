import OMAStatements.S_mo_137214
import Mathlib

/-!
Proof of `OMA.S_mo_137214.main` (Bestvina's PL Morse theory: passing a single critical
vertex), following the answer to https://mathoverflow.net/q/137214.
-/

namespace MO137214Aux

open Set Filter Topology

lemma main_proof
    (V : Type) [Fintype V] [DecidableEq V] (K : Set (Finset V))
    (_hK_down : ∀ {σ τ : Finset V}, σ ∈ K → τ ⊆ σ → τ ∈ K)
    (f : V → ℝ)
    (_hf_edge : ∀ {u w : V}, ({u, w} : Finset V) ∈ K → u ≠ w → f u ≠ f w)
    (a b : ℝ) (hab : a < b) (v : V) (hv_mem : ({v} : Finset V) ∈ K)
    (hfv : f v = b) (huniq : ∀ u : V, u ≠ v → f u < a ∨ b < f u) :
    let carrier : Set (V → ℝ) :=
      {x | (∀ u, 0 ≤ x u) ∧ (∑ u, x u = 1) ∧ ∃ σ ∈ K, ∀ u, 0 < x u → u ∈ σ}
    let F : (V → ℝ) → ℝ := fun x => ∑ u, x u * f u
    let A : Set (V → ℝ) := {x | x ∈ carrier ∧ F x = a}
    let B : Set (V → ℝ) := {x | x ∈ carrier ∧ a ≤ F x ∧ F x ≤ b}
    let L : Set (V → ℝ) :=
      {y | y ∈ carrier ∧ y v = 0 ∧ (∀ u, 0 < y u → f u < b) ∧
        ∃ σ : Finset V, insert v σ ∈ K ∧ ∀ u, 0 < y u → u ∈ σ}
    ∃ (att : L → A),
      Continuous att ∧
      (∀ (y : L) (u : V),
        (att y).1 u =
          ((a - F y.1) / (b - F y.1)) * (if u = v then 1 else 0) +
          ((b - a) / (b - F y.1)) * y.1 u) ∧
      let I := Set.Icc (0 : ℝ) 1
      let r : (A ⊕ (Unit ⊕ (L × I))) → (A ⊕ (Unit ⊕ (L × I))) → Prop := fun p q =>
        (∃ y : L,
          p = Sum.inr (Sum.inr (y, ⟨1, zero_le_one, le_rfl⟩)) ∧
          q = Sum.inr (Sum.inl ())) ∨
        (∃ y : L,
          p = Sum.inr (Sum.inr (y, ⟨0, le_rfl, zero_le_one⟩)) ∧
          q = Sum.inl (att y))
      ∃ (g : B → Quot r) (h : Quot r → B) (H : B × I → B),
        Continuous g ∧ Continuous h ∧ Continuous H ∧
        (∀ z : Quot r, g (h z) = z) ∧
        (∀ x : B, H (x, ⟨0, le_rfl, zero_le_one⟩) = x) ∧
        (∀ x : B, H (x, ⟨1, zero_le_one, le_rfl⟩) = h (g x)) ∧
        (∀ (x : B) (hxA : x.1 ∈ A),
          g x = Quot.mk r (Sum.inl ⟨x.1, hxA⟩) ∧
          h (Quot.mk r (Sum.inl ⟨x.1, hxA⟩)) = x ∧
          ∀ t : I, H (x, t) = x) := by
  intro carrier F A B L
  let sM : (V → ℝ) → ℝ := fun x => ∑ u : V, if f u < a then x u else 0
  let mM : (V → ℝ) → ℝ := fun x => ∑ u : V, if f u < a then x u * f u else 0
  let sP : (V → ℝ) → ℝ := fun x => ∑ u : V, if b < f u then x u else 0
  let mP : (V → ℝ) → ℝ := fun x => ∑ u : V, if b < f u then x u * f u else 0
  have hF_cont : Continuous F :=
    continuous_finsetSum _ fun u _ => (continuous_apply u).mul continuous_const
  have hsM_cont : Continuous sM :=
    continuous_finsetSum _ fun u _ => by by_cases h : f u < a <;> simp [h] <;> fun_prop
  have hmM_cont : Continuous mM :=
    continuous_finsetSum _ fun u _ => by by_cases h : f u < a <;> simp [h] <;> fun_prop
  have hsP_cont : Continuous sP :=
    continuous_finsetSum _ fun u _ => by by_cases h : b < f u <;> simp [h] <;> fun_prop
  have hmP_cont : Continuous mP :=
    continuous_finsetSum _ fun u _ => by by_cases h : b < f u <;> simp [h] <;> fun_prop
  have hsum_split : ∀ x : V → ℝ, sM x + x v + sP x = ∑ u : V, x u := by
    intro x
    have h1 : x v = ∑ u : V, if u = v then x u else 0 := by simp
    rw [h1]
    dsimp only [sM, sP]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases huv : u = v
    · subst huv; simp [hfv, not_lt.mpr (le_of_lt hab)]
    · rcases huniq u huv with hlt | hgt
      · simp [huv, hlt, not_lt.mpr (le_of_lt (hlt.trans hab))]
      · simp [huv, hgt, not_lt.mpr (le_of_lt (hab.trans hgt))]
  have hF_split : ∀ x : V → ℝ, mM x + x v * b + mP x = F x := by
    intro x
    have h1 : x v * b = ∑ u : V, if u = v then x u * f u else 0 := by simp [hfv]
    rw [h1]
    dsimp only [mM, mP, F]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases huv : u = v
    · subst huv; simp [hfv, not_lt.mpr (le_of_lt hab)]
    · rcases huniq u huv with hlt | hgt
      · simp [huv, hlt, not_lt.mpr (le_of_lt (hlt.trans hab))]
      · simp [huv, hgt, not_lt.mpr (le_of_lt (hab.trans hgt))]
  have hsM_nonneg : ∀ {x : V → ℝ}, (∀ u, 0 ≤ x u) → 0 ≤ sM x := fun hx =>
    Finset.sum_nonneg fun u _ => by split_ifs <;> [exact hx u; exact le_rfl]
  have hsP_nonneg : ∀ {x : V → ℝ}, (∀ u, 0 ≤ x u) → 0 ≤ sP x := fun hx =>
    Finset.sum_nonneg fun u _ => by split_ifs <;> [exact hx u; exact le_rfl]
  have hmM_le : ∀ {x : V → ℝ}, (∀ u, 0 ≤ x u) → mM x ≤ a * sM x := by
    intro x hx
    dsimp only [mM, sM]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    split_ifs with h
    · nlinarith [hx u]
    · simp
  have hmP_ge : ∀ {x : V → ℝ}, (∀ u, 0 ≤ x u) → b * sP x ≤ mP x := by
    intro x hx
    dsimp only [mP, sP]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    split_ifs with h
    · nlinarith [hx u]
    · simp
  have hsP_zero_iff : ∀ {x : V → ℝ}, (∀ u, 0 ≤ x u) → (sP x = 0 ↔ ∀ u, b < f u → x u = 0) := by
    intro x hx
    constructor
    · intro h0 u hu
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => by
        split_ifs <;> [exact hx w; exact le_rfl]).mp h0 u (Finset.mem_univ u)
      simpa [hu] using hterm
    · intro hall
      exact Finset.sum_eq_zero fun u _ => by split_ifs with h <;> [exact hall u h; rfl]
  have hsM_pos_of_sP_pos : ∀ {x : V → ℝ}, x ∈ B → 0 < sP x → 0 < sM x := by
    intro x hx hsPpos
    by_contra hle
    have hsm0 : sM x = 0 := le_antisymm (not_lt.mp hle) (hsM_nonneg hx.1.1)
    have hsm_all : ∀ u, f u < a → x u = 0 := by
      intro u hu
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => by
        split_ifs <;> [exact hx.1.1 w; exact le_rfl]).mp hsm0 u (Finset.mem_univ u)
      simpa [hu] using hterm
    have hmM0 : mM x = 0 := Finset.sum_eq_zero fun u _ => by
      split_ifs with h <;> [simp [hsm_all u h]; rfl]
    have hsum1 : x v + sP x = 1 := by
      have := hsum_split x; rw [hsm0, zero_add, hx.1.2.1] at this; exact this
    have hex_pos : ∃ u : V, b < f u ∧ 0 < x u := by
      by_contra hall
      push Not at hall
      have : sP x = 0 := (hsP_zero_iff hx.1.1).mpr fun u hu => le_antisymm (hall u hu) (hx.1.1 u)
      linarith
    obtain ⟨u₀, hu₀b, hu₀p⟩ := hex_pos
    have hmP_gt : b * sP x < mP x := by
      dsimp only [mP, sP]; rw [Finset.mul_sum]
      exact Finset.sum_lt_sum (fun u _ => by
        split_ifs with h <;> [nlinarith [hx.1.1 u]; simp])
        ⟨u₀, Finset.mem_univ u₀, by simp only [hu₀b, ↓reduceIte]; nlinarith⟩
    have hF_eq : F x = x v * b + mP x := by
      have := hF_split x; rw [hmM0, zero_add] at this; exact this.symm
    have hmul : b = x v * b + b * sP x := by
      calc b = 1 * b := (one_mul b).symm
        _ = (x v + sP x) * b := by rw [hsum1]
        _ = x v * b + b * sP x := by ring
    linarith [hx.2.2, hmP_gt, hF_eq, hmul]
  have hdenom_pos : ∀ {x : V → ℝ}, (∀ u, 0 ≤ x u) → 0 < sP x → 0 < sM x →
      0 < mP x * sM x - mM x * sP x := by
    intro x hx hsPp hsMp
    have h1 := hmP_ge hx
    have h2 := hmM_le hx
    have h3 : a * sP x < b * sP x := mul_lt_mul_of_pos_right hab hsPp
    nlinarith
  have hx_le_sM : ∀ {x : V → ℝ}, (∀ u, 0 ≤ x u) → ∀ u, f u < a → x u ≤ sM x := by
    intro x hx u hu
    let gM : V → ℝ := fun w => if f w < a then x w else 0
    have hle : gM u ≤ ∑ w : V, gM w :=
      Finset.single_le_sum (fun w _ => by dsimp [gM]; split_ifs <;> [exact hx w; exact le_rfl])
        (Finset.mem_univ u)
    simpa [gM, sM, hu] using hle
  have hx_le_sP : ∀ {x : V → ℝ}, (∀ u, 0 ≤ x u) → ∀ u, b < f u → x u ≤ sP x := by
    intro x hx u hu
    let gP : V → ℝ := fun w => if b < f w then x w else 0
    have hle : gP u ≤ ∑ w : V, gP w :=
      Finset.single_le_sum (fun w _ => by dsimp [gP]; split_ifs <;> [exact hx w; exact le_rfl])
        (Finset.mem_univ u)
    simpa [gP, sP, hu] using hle
  -- Vertex δ_v
  let δv : V → ℝ := fun u => if u = v then 1 else 0
  have hδv_mem_carrier : δv ∈ carrier :=
    ⟨fun u => by dsimp [δv]; split_ifs <;> norm_num,
     by simp [δv],
     ⟨{v}, hv_mem, fun u hu => by
       dsimp [δv] at hu; split_ifs at hu with h <;> [simpa using h; norm_num at hu]⟩⟩
  have hF_δv : F δv = b := by simp [F, δv, hfv]
  have hsP_δv : sP δv = 0 := (hsP_zero_iff hδv_mem_carrier.1).mpr fun u hu => by
    have huv : u ≠ v := fun h => by subst h; linarith [hfv]
    simp [δv, huv]
  -- Step 1: Attaching map att : L → A
  have hFy_lt_a : ∀ y : L, F y.1 < a := by
    intro y
    have hlt_all : ∀ u : V, 0 < y.1 u → f u < a := by
      intro u hu
      have huv : u ≠ v := fun h => by subst h; linarith [y.2.2.1]
      exact (huniq u huv).resolve_right (not_lt.mpr (le_of_lt (y.2.2.2.1 u hu)))
    have hex_pos : ∃ u : V, 0 < y.1 u := by
      by_contra hall; push Not at hall
      have h0 : ∑ u : V, y.1 u = 0 :=
        Finset.sum_eq_zero fun u _ => le_antisymm (hall u) (y.2.1.1 u)
      linarith [y.2.1.2.1]
    obtain ⟨u₀, hu₀⟩ := hex_pos
    calc F y.1 = ∑ u : V, y.1 u * f u := rfl
      _ < ∑ u : V, y.1 u * a := Finset.sum_lt_sum (fun u _ => by
        rcases eq_or_lt_of_le (y.2.1.1 u) with h0 | hp
        · rw [← h0]; simp
        · exact mul_le_mul_of_nonneg_left (le_of_lt (hlt_all u hp)) (le_of_lt hp))
        ⟨u₀, Finset.mem_univ u₀, mul_lt_mul_of_pos_left (hlt_all u₀ hu₀) hu₀⟩
      _ = (∑ u : V, y.1 u) * a := by rw [Finset.sum_mul]
      _ = a := by rw [y.2.1.2.1, one_mul]
  let attFun : L → V → ℝ := fun y u =>
    ((a - F y.1) / (b - F y.1)) * δv u + ((b - a) / (b - F y.1)) * y.1 u
  have hatt_mem : ∀ y : L, attFun y ∈ A := by
    intro y
    have hFy := hFy_lt_a y
    have hden : 0 < b - F y.1 := by linarith
    have ht0_pos : 0 < (a - F y.1) / (b - F y.1) := div_pos (by linarith) hden
    have ht1_pos : 0 < (b - a) / (b - F y.1) := div_pos (by linarith) hden
    have ht_sum : (a - F y.1) / (b - F y.1) + (b - a) / (b - F y.1) = 1 := by
      field_simp; ring
    obtain ⟨σ, hσK, hσy⟩ := y.2.2.2.2
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro u; exact add_nonneg (mul_nonneg (le_of_lt ht0_pos) (hδv_mem_carrier.1 u))
        (mul_nonneg (le_of_lt ht1_pos) (y.2.1.1 u))
    · dsimp only [attFun]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hδv_mem_carrier.2.1, y.2.1.2.1, mul_one, mul_one]
      exact ht_sum
    · refine ⟨insert v σ, hσK, fun u hu => ?_⟩
      dsimp only [attFun] at hu
      by_cases huv : u = v
      · subst huv; exact Finset.mem_insert_self _ _
      · simp only [δv, huv, ↓reduceIte, mul_zero, zero_add] at hu
        exact Finset.mem_insert_of_mem (hσy u (pos_of_mul_pos_right hu (le_of_lt ht1_pos)))
    · dsimp only [F, attFun]
      have hlin : ∑ u : V,
          (((a - F y.1) / (b - F y.1)) * δv u + ((b - a) / (b - F y.1)) * y.1 u) * f u =
          ((a - F y.1) / (b - F y.1)) * F δv + ((b - a) / (b - F y.1)) * F y.1 := by
        dsimp only [F]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => by ring
      rw [hlin, hF_δv]; field_simp; ring
  let att : L → A := fun y => ⟨attFun y, hatt_mem y⟩
  have hatt_cont : Continuous att := by
    refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
    have hFc : Continuous (fun y : L => F y.1) := hF_cont.comp continuous_subtype_val
    have hne : ∀ y : L, b - F y.1 ≠ 0 := fun y => by linarith [hFy_lt_a y]
    exact (((continuous_const.sub hFc).div (continuous_const.sub hFc) hne).mul continuous_const).add
      ((continuous_const.div (continuous_const.sub hFc) hne).mul
        ((continuous_apply u).comp continuous_subtype_val))
  -- Step 2: Adjunction space Q = Quot r and strong deformation retract AC ⊆ B
  let I := Set.Icc (0 : ℝ) 1
  let r : (A ⊕ (Unit ⊕ (L × I))) → (A ⊕ (Unit ⊕ (L × I))) → Prop := fun p q =>
    (∃ y : L,
      p = Sum.inr (Sum.inr (y, ⟨1, zero_le_one, le_rfl⟩)) ∧
      q = Sum.inr (Sum.inl ())) ∨
    (∃ y : L,
      p = Sum.inr (Sum.inr (y, ⟨0, le_rfl, zero_le_one⟩)) ∧
      q = Sum.inl (att y))
  let AC : Set (V → ℝ) := {x | x ∈ B ∧ (F x = a ∨ sP x = 0)}
  let ψRaw : (A ⊕ (Unit ⊕ (L × I))) → V → ℝ := fun p =>
    match p with
    | Sum.inl x => x.1
    | Sum.inr (Sum.inl ()) => δv
    | Sum.inr (Sum.inr (y, s)) => fun u => (1 - s.1) * (att y).1 u + s.1 * δv u
  have hψ_mem : ∀ p, ψRaw p ∈ AC := by
    intro p
    rcases p with x | ⟨⟩ | ⟨y, s⟩
    · exact ⟨⟨x.2.1, le_of_eq x.2.2.symm, le_of_lt (x.2.2.symm ▸ hab)⟩, Or.inl x.2.2⟩
    · refine ⟨⟨hδv_mem_carrier, ?_, ?_⟩, Or.inr hsP_δv⟩
      · rw [hF_δv]; exact le_of_lt hab
      · rw [hF_δv]
    · obtain ⟨σ, hσK, hσy⟩ := y.2.2.2.2
      have hatt_sP : sP (att y).1 = 0 := (hsP_zero_iff (att y).2.1.1).mpr fun u hu => by
        have huv : u ≠ v := fun h => by subst h; linarith [hfv]
        have hyu : y.1 u = 0 := by
          by_contra hne
          have hpos : 0 < y.1 u := lt_of_le_of_ne (y.2.1.1 u) (Ne.symm hne)
          linarith [y.2.2.2.1 u hpos]
        simp [att, attFun, δv, huv, hyu]
      have hlinF : F (fun u => (1 - s.1) * (att y).1 u + s.1 * δv u) =
          (1 - s.1) * a + s.1 * b := by
        dsimp only [F]
        have : ∑ u : V, ((1 - s.1) * (att y).1 u + s.1 * δv u) * f u =
            (1 - s.1) * F (att y).1 + s.1 * F δv := by
          dsimp only [F]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ => by ring
        rw [this, (att y).2.2, hF_δv]
      refine ⟨⟨⟨?_, ?_, ?_⟩, by rw [hlinF]; nlinarith [s.2.1, s.2.2],
          by rw [hlinF]; nlinarith [s.2.1, s.2.2]⟩, Or.inr ?_⟩
      · intro u; exact add_nonneg (mul_nonneg (by linarith [s.2.2]) ((att y).2.1.1 u))
          (mul_nonneg s.2.1 (hδv_mem_carrier.1 u))
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            (att y).2.1.2.1, hδv_mem_carrier.2.1]; ring
      · refine ⟨insert v σ, hσK, fun u hu => ?_⟩
        by_cases huv : u = v
        · subst huv; exact Finset.mem_insert_self _ _
        · have hdu : δv u = 0 := by simp [δv, huv]
          change 0 < (1 - s.1) * (att y).1 u + s.1 * δv u at hu
          rw [hdu, mul_zero, add_zero] at hu
          have hpos : 0 < (att y).1 u := pos_of_mul_pos_right hu (by linarith [s.2.2])
          have hden : 0 < b - F y.1 := by linarith [hFy_lt_a y]
          simp only [att, attFun, δv, huv, ↓reduceIte, mul_zero, zero_add] at hpos
          exact Finset.mem_insert_of_mem
            (hσy u (pos_of_mul_pos_right hpos (le_of_lt (div_pos (by linarith) hden))))
      · refine (hsP_zero_iff fun u => add_nonneg
          (mul_nonneg (by linarith [s.2.2]) ((att y).2.1.1 u))
          (mul_nonneg s.2.1 (hδv_mem_carrier.1 u))).mpr fun u hu => ?_
        have hdu : δv u = 0 := by
          have huv : u ≠ v := fun h => by subst h; linarith [hfv]
          simp [δv, huv]
        have hau : (att y).1 u = 0 := (hsP_zero_iff (att y).2.1.1).mp hatt_sP u hu
        simp [hau, hdu]
  let ψ : (A ⊕ (Unit ⊕ (L × I))) → AC := fun p => ⟨ψRaw p, hψ_mem p⟩
  have hψ_cont : Continuous ψ := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_sum_dom.mpr ⟨continuous_subtype_val,
      continuous_sum_dom.mpr ⟨continuous_const, continuous_pi fun u => ?_⟩⟩
    have hc1 : Continuous (fun p : L × I => 1 - p.2.1) :=
      continuous_const.sub (continuous_subtype_val.comp continuous_snd)
    have hc2 : Continuous (fun p : L × I => (att p.1).1 u) :=
      (continuous_apply u).comp (continuous_subtype_val.comp (hatt_cont.comp continuous_fst))
    have hc3 : Continuous (fun p : L × I => p.2.1 * δv u) :=
      (continuous_subtype_val.comp continuous_snd).mul continuous_const
    exact (hc1.mul hc2).add hc3
  have hψ_resp : ∀ p q, r p q → ψ p = ψ q := by
    rintro p q (⟨y, rfl, rfl⟩ | ⟨y, rfl, rfl⟩)
    · apply Subtype.ext; funext u; simp [ψ, ψRaw]
    · apply Subtype.ext; funext u; simp [ψ, ψRaw]
  let hAC : Quot r → AC := Quot.lift ψ hψ_resp
  have hhAC_cont : Continuous hAC := continuous_quot_lift hψ_resp hψ_cont
  -- Bijectivity of hAC
  have hδv_not_A : δv ∉ A := fun h => by linarith [h.2, hF_δv]
  have hψ_cone_F : ∀ (y : L) (s : I),
      F (ψRaw (Sum.inr (Sum.inr (y, s)))) = (1 - s.1) * a + s.1 * b := by
    intro y s
    dsimp only [F, ψRaw]
    have : ∑ u : V, ((1 - s.1) * (att y).1 u + s.1 * δv u) * f u =
        (1 - s.1) * F (att y).1 + s.1 * F δv := by
      dsimp only [F]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [this, (att y).2.2, hF_δv]
  have hψ_cone_recover : ∀ (y : L) (s : I), s.1 < 1 →
      let xv := ψRaw (Sum.inr (Sum.inr (y, s))) v
      xv < 1 ∧ ∀ u, u ≠ v → y.1 u = ψRaw (Sum.inr (Sum.inr (y, s))) u / (1 - xv) := by
    intro y s hs1
    have hFy := hFy_lt_a y
    have hden : 0 < b - F y.1 := by linarith
    set t0 := (a - F y.1) / (b - F y.1)
    have ht0_lt1 : t0 < 1 := (div_lt_one hden).mpr (by linarith)
    have hxv_eq : ψRaw (Sum.inr (Sum.inr (y, s))) v = (1 - s.1) * t0 + s.1 := by
      simp only [ψRaw, att, attFun, δv, ↓reduceIte, mul_one, y.2.2.1, mul_zero, add_zero, t0]
    have h1mxv : 1 - ψRaw (Sum.inr (Sum.inr (y, s))) v = (1 - s.1) * (1 - t0) := by
      rw [hxv_eq]; ring
    have hpos : 0 < 1 - ψRaw (Sum.inr (Sum.inr (y, s))) v := by
      rw [h1mxv]; exact mul_pos (by linarith) (by linarith)
    refine ⟨by linarith, fun u huv => ?_⟩
    have hu : ψRaw (Sum.inr (Sum.inr (y, s))) u = (1 - s.1) * (1 - t0) * y.1 u := by
      simp only [ψRaw, att, attFun, δv, huv, ↓reduceIte, mul_zero, zero_add, add_zero, t0]
      have hne : b - F y.1 ≠ 0 := ne_of_gt hden
      field_simp; ring
    have hne : (1 - s.1) * (1 - t0) ≠ 0 := ne_of_gt (mul_pos (by linarith) (by linarith))
    rw [hu, h1mxv, mul_div_cancel_left₀ _ hne]
  have hnorm_eq_mk : ∀ p : A ⊕ (Unit ⊕ (L × I)),
      ∃ p', Quot.mk r p = Quot.mk r p' ∧
        (∀ y, p' ≠ Sum.inr (Sum.inr (y, ⟨1, zero_le_one, le_rfl⟩))) ∧
        (∀ y, p' ≠ Sum.inr (Sum.inr (y, ⟨0, le_rfl, zero_le_one⟩))) := by
    rintro (x | ⟨⟩ | ⟨y, s⟩)
    · exact ⟨Sum.inl x, rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩
    · exact ⟨Sum.inr (Sum.inl ()), rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩
    · by_cases h1 : s.1 = 1
      · have hs : s = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext h1
        subst hs
        exact ⟨Sum.inr (Sum.inl ()), Quot.sound (Or.inl ⟨y, rfl, rfl⟩),
          fun _ h => by simp at h, fun _ h => by simp at h⟩
      · by_cases h0 : s.1 = 0
        · have hs : s = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext h0
          subst hs
          exact ⟨Sum.inl (att y), Quot.sound (Or.inr ⟨y, rfl, rfl⟩),
            fun _ h => by simp at h, fun _ h => by simp at h⟩
        · refine ⟨Sum.inr (Sum.inr (y, s)), rfl, fun _ h => ?_, fun _ h => ?_⟩
          · exact h1 (congrArg (fun z => z.2.1) (Sum.inr.inj (Sum.inr.inj h)))
          · exact h0 (congrArg (fun z => z.2.1) (Sum.inr.inj (Sum.inr.inj h)))
  have hhAC_inj : Function.Injective hAC := by
    intro z₁ z₂ heq
    induction z₁ using Quot.ind with
    | _ p₁ =>
    induction z₂ using Quot.ind with
    | _ p₂ =>
    obtain ⟨q₁, hq1, hq1_1, hq1_0⟩ := hnorm_eq_mk p₁
    obtain ⟨q₂, hq2, hq2_1, hq2_0⟩ := hnorm_eq_mk p₂
    rw [hq1, hq2] at heq ⊢
    have hraw : ψRaw q₁ = ψRaw q₂ := congrArg Subtype.val heq
    rcases q₁ with x₁ | ⟨⟩ | ⟨y₁, s₁⟩ <;> rcases q₂ with x₂ | ⟨⟩ | ⟨y₂, s₂⟩
    · exact congrArg (Quot.mk r ∘ Sum.inl) (Subtype.ext hraw)
    · exact (hδv_not_A (by dsimp only [ψRaw] at hraw; rw [← hraw]; exact x₁.2)).elim
    · have hs2_pos : 0 < s₂.1 := lt_of_le_of_ne s₂.2.1 fun h0 =>
        hq2_0 y₂ (by congr 3; exact Subtype.ext h0.symm)
      have := congrArg F hraw
      rw [x₁.2.2, hψ_cone_F y₂ s₂] at this
      nlinarith
    · exact (hδv_not_A (by dsimp only [ψRaw] at hraw; rw [hraw]; exact x₂.2)).elim
    · rfl
    · have hs2_lt : s₂.1 < 1 := lt_of_le_of_ne s₂.2.2 fun h1 =>
        hq2_1 y₂ (by congr 3; exact Subtype.ext h1)
      have := congrArg F hraw
      rw [hF_δv, hψ_cone_F y₂ s₂] at this
      nlinarith
    · have hs1_pos : 0 < s₁.1 := lt_of_le_of_ne s₁.2.1 fun h0 =>
        hq1_0 y₁ (by congr 3; exact Subtype.ext h0.symm)
      have := congrArg F hraw
      rw [x₂.2.2, hψ_cone_F y₁ s₁] at this
      nlinarith
    · have hs1_lt : s₁.1 < 1 := lt_of_le_of_ne s₁.2.2 fun h1 =>
        hq1_1 y₁ (by congr 3; exact Subtype.ext h1)
      have := congrArg F hraw
      rw [hF_δv, hψ_cone_F y₁ s₁] at this
      nlinarith
    · have hs1_lt : s₁.1 < 1 := lt_of_le_of_ne s₁.2.2 fun h1 =>
        hq1_1 y₁ (by congr 3; exact Subtype.ext h1)
      have hs2_lt : s₂.1 < 1 := lt_of_le_of_ne s₂.2.2 fun h1 =>
        hq2_1 y₂ (by congr 3; exact Subtype.ext h1)
      have hr1 := hψ_cone_recover y₁ s₁ hs1_lt
      have hr2 := hψ_cone_recover y₂ s₂ hs2_lt
      have hy_eq : y₁ = y₂ := by
        apply Subtype.ext; funext u
        by_cases huv : u = v
        · subst huv; rw [y₁.2.2.1, y₂.2.2.1]
        · rw [hr1.2 u huv, hr2.2 u huv, hraw]
      subst hy_eq
      have hFs := congrArg F hraw
      rw [hψ_cone_F y₁ s₁, hψ_cone_F y₁ s₂] at hFs
      have hs_eq : s₁ = s₂ := Subtype.ext (by nlinarith)
      subst hs_eq
      rfl
  have hhAC_surj : Function.Surjective hAC := by
    intro ⟨x, hxB, hxAC⟩
    rcases hxAC with hxA | hxsP0
    · exact ⟨Quot.mk r (Sum.inl ⟨x, hxB.1, hxA⟩), rfl⟩
    · by_cases hx1 : x v = 1
      · refine ⟨Quot.mk r (Sum.inr (Sum.inl ())), Subtype.ext (funext fun u => ?_)⟩
        by_cases huv : u = v
        · subst huv; simp [hAC, ψ, ψRaw, δv, hx1]
        · have hzero : x u = 0 := by
            have hsum_rest : ∑ w ∈ Finset.univ.erase v, x w = 0 := by
              have h := Finset.add_sum_erase Finset.univ x (Finset.mem_univ v)
              linarith [hxB.1.2.1]
            exact (Finset.sum_eq_zero_iff_of_nonneg fun w _ => hxB.1.1 w).mp hsum_rest u
              (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩)
          simp [hAC, ψ, ψRaw, δv, huv, hzero]
      · have hx_lt1 : x v < 1 := by
          by_contra hge; push Not at hge
          have hle1 : x v ≤ 1 := by
            rw [← hxB.1.2.1]
            exact Finset.single_le_sum (fun w _ => hxB.1.1 w) (Finset.mem_univ v)
          exact hx1 (le_antisymm hle1 hge)
        have h1m : 0 < 1 - x v := by linarith
        let yRaw : V → ℝ := fun u => if u = v then 0 else x u / (1 - x v)
        have hy_sum : ∑ u : V, yRaw u = 1 := by
          have h := Finset.add_sum_erase Finset.univ x (Finset.mem_univ v)
          have hsum_e : ∑ w ∈ Finset.univ.erase v, x w = 1 - x v := by linarith [hxB.1.2.1]
          have h1 : ∑ u : V, yRaw u = (∑ w ∈ Finset.univ.erase v, x w) / (1 - x v) := by
            rw [← Finset.add_sum_erase Finset.univ yRaw (Finset.mem_univ v)]
            simp only [yRaw, ↓reduceIte, zero_add, Finset.sum_div]
            refine Finset.sum_congr rfl fun w hw => by
              simp [(Finset.mem_erase.mp hw).1]
          rw [h1, hsum_e, div_self (ne_of_gt h1m)]
        have hxsP_all := (hsP_zero_iff hxB.1.1).mp hxsP0
        obtain ⟨σ, hσK, hσx⟩ := hxB.1.2.2
        have hy_mem_L : yRaw ∈ L := by
          refine ⟨⟨fun u => by dsimp [yRaw]; split_ifs <;> [exact le_rfl; exact div_nonneg (hxB.1.1 u) (le_of_lt h1m)],
            hy_sum, ⟨σ, hσK, fun u hu => by
              dsimp [yRaw] at hu; split_ifs at hu with huv
              · norm_num at hu
              · exact hσx u (by
                  by_contra hle; push Not at hle
                  have : x u = 0 := le_antisymm hle (hxB.1.1 u)
                  simp [this] at hu)⟩⟩,
            by simp [yRaw],
            fun u hu => by
              dsimp [yRaw] at hu; split_ifs at hu with huv
              · norm_num at hu
              · have hxu : 0 < x u := by
                  by_contra hle; push Not at hle
                  have : x u = 0 := le_antisymm hle (hxB.1.1 u)
                  simp [this] at hu
                exact (huniq u huv).resolve_right (fun hgt => by linarith [hxsP_all u hgt]) |>
                  fun hlt => hlt.trans hab,
            ⟨σ.erase v, ?_, fun u hu => by
              dsimp [yRaw] at hu; split_ifs at hu with huv
              · norm_num at hu
              · refine Finset.mem_erase.mpr ⟨huv, hσx u (by
                  by_contra hle; push Not at hle
                  have : x u = 0 := le_antisymm hle (hxB.1.1 u)
                  simp [this] at hu)⟩⟩⟩
          exact _hK_down hσK (Finset.insert_subset_iff.mpr ⟨by
            by_cases hvs : v ∈ σ
            · exact hvs
            · -- if v ∉ σ, x v = 0, contradicting F x ≥ a
              have hxv0 : x v = 0 := by
                by_contra hne
                exact hvs (hσx v (lt_of_le_of_ne (hxB.1.1 v) (Ne.symm hne)))
              have : F x < a := by
                have hFx_eq : F x = ∑ w ∈ Finset.univ.erase v, x w * f w := by
                  dsimp only [F]
                  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v), hxv0, zero_mul, zero_add]
                have hex_p : ∃ w ∈ Finset.univ.erase v, 0 < x w := by
                  by_contra hall; push Not at hall
                  have h0 : ∑ w ∈ Finset.univ.erase v, x w = 0 :=
                    Finset.sum_eq_zero fun w hw => le_antisymm (hall w hw) (hxB.1.1 w)
                  have := Finset.add_sum_erase Finset.univ x (Finset.mem_univ v)
                  linarith [hxB.1.2.1]
                obtain ⟨w₀, hw₀, hxw₀⟩ := hex_p
                have hlt_w : ∀ w ∈ Finset.univ.erase v, 0 < x w → f w < a := fun w hw hpw =>
                  (huniq w (Finset.mem_erase.mp hw).1).resolve_right
                    (fun hgt => by linarith [hxsP_all w hgt])
                calc F x = ∑ w ∈ Finset.univ.erase v, x w * f w := hFx_eq
                  _ < ∑ w ∈ Finset.univ.erase v, x w * a :=
                    Finset.sum_lt_sum (fun w hw => by
                      rcases eq_or_lt_of_le (hxB.1.1 w) with h0 | hp
                      · rw [← h0]; simp
                      · exact mul_le_mul_of_nonneg_left (le_of_lt (hlt_w w hw hp)) (le_of_lt hp))
                      ⟨w₀, hw₀, mul_lt_mul_of_pos_left (hlt_w w₀ hw₀ hxw₀) hxw₀⟩
                  _ = (∑ w ∈ Finset.univ.erase v, x w) * a := by rw [Finset.sum_mul]
                  _ = a := by
                    have := Finset.add_sum_erase Finset.univ x (Finset.mem_univ v)
                    rw [hxv0, zero_add] at this; rw [this, hxB.1.2.1, one_mul]
              linarith [hxB.2.1],
            Finset.erase_subset v σ⟩)
        let y : L := ⟨yRaw, hy_mem_L⟩
        have hFy : F y.1 < a := hFy_lt_a y
        have hFx_rel : F x = x v * b + (1 - x v) * F y.1 := by
          dsimp only [F, y, yRaw]
          rw [← Finset.add_sum_erase Finset.univ (fun u => x u * f u) (Finset.mem_univ v), hfv,
              ← Finset.add_sum_erase Finset.univ (fun u => (if u = v then 0 else x u / (1 - x v)) * f u)
                (Finset.mem_univ v)]
          simp only [↓reduceIte, zero_mul, zero_add, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun w hw => ?_
          simp [(Finset.mem_erase.mp hw).1]; field_simp
        set t0 := (a - F y.1) / (b - F y.1)
        have hden : 0 < b - F y.1 := by linarith
        have ht0_lt1 : t0 < 1 := (div_lt_one hden).mpr (by linarith)
        have ht0_le : t0 ≤ x v := by
          rw [div_le_iff₀ hden]; nlinarith [hxB.2.1, hFx_rel]
        let sVal : ℝ := (x v - t0) / (1 - t0)
        have hs_mem : sVal ∈ I :=
          ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
        let s : I := ⟨sVal, hs_mem⟩
        refine ⟨Quot.mk r (Sum.inr (Sum.inr (y, s))), Subtype.ext (funext fun u => ?_)⟩
        have h1ms : 1 - s.1 = (1 - x v) / (1 - t0) := by
          have hne1 : 1 - t0 ≠ 0 := by linarith
          dsimp only [s, sVal]; field_simp; ring
        have hne1 : 1 - t0 ≠ 0 := by linarith
        by_cases huv : u = v
        · subst u
          simp only [hAC, ψ, ψRaw, att, attFun, δv, ↓reduceIte, mul_one, y.2.2.1, mul_zero, add_zero]
          change (1 - s.1) * t0 + s.1 = x v
          rw [h1ms]; dsimp only [s, sVal]; field_simp; ring
        · simp only [hAC, ψ, ψRaw, att, attFun, δv, huv, ↓reduceIte, mul_zero, zero_add, add_zero]
          have h1mt0 : 1 - t0 = (b - a) / (b - F y.1) := by
            dsimp only [t0]; field_simp; ring
          have hyu : y.1 u = x u / (1 - x v) := by simp [y, yRaw, huv]
          rw [h1ms, hyu, ← h1mt0]
          have hne1 : 1 - t0 ≠ 0 := by linarith
          have hne2 : 1 - x v ≠ 0 := by linarith
          field_simp
  -- Compactness of A, L, I, Q and homeomorphism e : Q ≃ₜ AC
  have hK_closed : IsClosed carrier := by
    have h1 : IsClosed {x : V → ℝ | ∀ u, 0 ≤ x u} := by
      have : {x : V → ℝ | ∀ u, 0 ≤ x u} = ⋂ u : V, {x : V → ℝ | (0 : ℝ) ≤ x u} := by
        ext x; simp
      rw [this]
      exact isClosed_iInter fun u => isClosed_le continuous_const (continuous_apply u)
    have h2 : IsClosed {x : V → ℝ | ∑ u, x u = 1} :=
      isClosed_eq (continuous_finsetSum _ fun u _ => continuous_apply u) continuous_const
    have h3 : IsClosed {x : V → ℝ | ∃ σ ∈ K, ∀ u, 0 < x u → u ∈ σ} := by
      have heq : {x : V → ℝ | ∃ σ ∈ K, ∀ u, 0 < x u → u ∈ σ} =
          ⋃ σ : Finset V, ⋃ (_ : σ ∈ K), ⋂ u : V, ⋂ (_ : u ∉ σ), {x : V → ℝ | x u ≤ 0} := by
        ext x; simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, exists_prop]
        exact ⟨fun ⟨σ, hσ, h⟩ => ⟨σ, hσ, fun u hu => not_lt.mp fun hp => hu (h u hp)⟩,
               fun ⟨σ, hσ, h⟩ => ⟨σ, hσ, fun u hp => by_contra fun hu => not_le.mpr hp (h u hu)⟩⟩
      rw [heq]
      refine (Set.toFinite (K : Set (Finset V))).isClosed_biUnion fun σ _ => ?_
      exact isClosed_iInter fun u => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply u) continuous_const
    exact h1.inter (h2.inter h3)
  have hcarrier_compact : IsCompact carrier := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : V => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    refine hbox.of_isClosed_subset hK_closed fun x hx u _ => ⟨hx.1 u, ?_⟩
    rw [← hx.2.1]; exact Finset.single_le_sum (fun w _ => hx.1 w) (Finset.mem_univ u)
  have hA_compact : IsCompact A :=
    hcarrier_compact.of_isClosed_subset
      (hK_closed.inter (isClosed_eq hF_cont continuous_const)) fun _ hx => hx.1
  have hL_closed : IsClosed L := by
    have h1 : IsClosed {y : V → ℝ | y v = 0} := isClosed_eq (continuous_apply v) continuous_const
    have h2 : IsClosed {y : V → ℝ | ∀ u, 0 < y u → f u < b} := by
      have heq : {y : V → ℝ | ∀ u, 0 < y u → f u < b} =
          ⋂ u : V, ⋂ (_ : b ≤ f u), {y : V → ℝ | y u ≤ 0} := by
        ext y; simp only [mem_ofPred_eq, mem_iInter]
        exact ⟨fun h u hu => not_lt.mp fun hp => not_lt.mpr hu (h u hp),
               fun h u hp => by_contra fun hge => not_le.mpr hp (h u (not_lt.mp hge))⟩
      rw [heq]
      exact isClosed_iInter fun u => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply u) continuous_const
    have h3 : IsClosed {y : V → ℝ | ∃ σ : Finset V, insert v σ ∈ K ∧ ∀ u, 0 < y u → u ∈ σ} := by
      have heq : {y : V → ℝ | ∃ σ : Finset V, insert v σ ∈ K ∧ ∀ u, 0 < y u → u ∈ σ} =
          ⋃ σ : Finset V, ⋃ (_ : insert v σ ∈ K),
            ⋂ u : V, ⋂ (_ : u ∉ σ), {y : V → ℝ | y u ≤ 0} := by
        ext y; simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, exists_prop]
        exact ⟨fun ⟨σ, hσ, h⟩ => ⟨σ, hσ, fun u hu => not_lt.mp fun hp => hu (h u hp)⟩,
               fun ⟨σ, hσ, h⟩ => ⟨σ, hσ, fun u hp => by_contra fun hu => not_le.mpr hp (h u hu)⟩⟩
      rw [heq]
      exact (Set.toFinite {σ : Finset V | insert v σ ∈ K}).isClosed_biUnion fun σ _ =>
        isClosed_iInter fun u => isClosed_iInter fun _ =>
          isClosed_le (continuous_apply u) continuous_const
    exact hK_closed.inter (h1.inter (h2.inter h3))
  have hL_compact : IsCompact L :=
    hcarrier_compact.of_isClosed_subset hL_closed fun _ hy => hy.1
  haveI : CompactSpace A := isCompact_iff_compactSpace.mp hA_compact
  haveI : CompactSpace L := isCompact_iff_compactSpace.mp hL_compact
  haveI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  haveI : CompactSpace (Quot r) :=
    Quot.mk_surjective.compactSpace continuous_quot_mk
  let e : Quot r ≃ₜ AC :=
    hhAC_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective hAC ⟨hhAC_inj, hhAC_surj⟩)
  -- Step 3: Strong deformation retraction of B onto AC (keeping x v fixed!)
  let flow : B × I → V → ℝ := fun p u =>
    let x := p.1.1; let t := p.2.1
    if sP x = 0 ∨ sM x = 0 then x u
    else
      let θ := min 1 ((F x - a) * sM x / (mP x * sM x - mM x * sP x))
      if b < f u then (1 - t * θ) * x u
      else if f u < a then (1 + t * θ * sP x / sM x) * x u
      else x u
  have hflow_bounds : ∀ (x : B) (t : I),
      0 < sP x.1 →
      0 < sM x.1 ∧
      0 < mP x.1 * sM x.1 - mM x.1 * sP x.1 ∧
      0 ≤ min 1 ((F x.1 - a) * sM x.1 / (mP x.1 * sM x.1 - mM x.1 * sP x.1)) ∧
      min 1 ((F x.1 - a) * sM x.1 / (mP x.1 * sM x.1 - mM x.1 * sP x.1)) ≤ 1 := by
    intro x _ hsPp
    have hsMp := hsM_pos_of_sP_pos x.2 hsPp
    have hden := hdenom_pos x.2.1.1 hsPp hsMp
    exact ⟨hsMp, hden, le_min zero_le_one (div_nonneg (mul_nonneg (by linarith [x.2.2.1])
      (le_of_lt hsMp)) (le_of_lt hden)), min_le_left _ _⟩
  have hflow_mem_B : ∀ p : B × I, flow p ∈ B := by
    intro ⟨x, t⟩
    by_cases h0 : sP x.1 = 0 ∨ sM x.1 = 0
    · simpa [flow, h0] using x.2
    push Not at h0
    have hsPp : 0 < sP x.1 := lt_of_le_of_ne (hsP_nonneg x.2.1.1) (Ne.symm h0.1)
    have ⟨hsMp, hden, hθ0, hθ1⟩ := hflow_bounds x t hsPp
    set θ := min 1 ((F x.1 - a) * sM x.1 / (mP x.1 * sM x.1 - mM x.1 * sP x.1))
    have htθ0 : 0 ≤ t.1 * θ := mul_nonneg t.2.1 hθ0
    have htθ1 : t.1 * θ ≤ 1 := by nlinarith [t.2.1, t.2.2]
    have hfl_eq : ∀ u, flow (x, t) u =
        if b < f u then (1 - t.1 * θ) * x.1 u
        else if f u < a then (1 + t.1 * θ * sP x.1 / sM x.1) * x.1 u
        else x.1 u := by
      intro u; dsimp only [flow]; simp only [h0.1, h0.2, or_self, ↓reduceIte]; rfl
    have hsum : ∑ u : V, flow (x, t) u = 1 := by
      have hsp := hsum_split (flow (x, t))
      have hsm_f : sM (flow (x, t)) = (1 + t.1 * θ * sP x.1 / sM x.1) * sM x.1 := by
        dsimp only [sM]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs with hlt
        · rw [hfl_eq u, if_neg (not_lt.mpr (le_of_lt (hlt.trans hab))), if_pos hlt]
        · simp
      have hsP_f : sP (flow (x, t)) = (1 - t.1 * θ) * sP x.1 := by
        dsimp only [sP]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs with hgt
        · rw [hfl_eq u, if_pos hgt]
        · simp
      have hxv_f : flow (x, t) v = x.1 v := by
        rw [hfl_eq v]; simp [hfv, not_lt.mpr (le_of_lt hab)]
      rw [← hsp, hsm_f, hsP_f, hxv_f]
      have h1 := hsum_split x.1
      rw [x.2.1.2.1] at h1
      have : sM x.1 ≠ 0 := ne_of_gt hsMp
      field_simp; linarith [h1]
    have hF_val : F (flow (x, t)) =
        F x.1 - t.1 * θ * (mP x.1 * sM x.1 - mM x.1 * sP x.1) / sM x.1 := by
      have hfp := hF_split (flow (x, t))
      have hmM_f : mM (flow (x, t)) = (1 + t.1 * θ * sP x.1 / sM x.1) * mM x.1 := by
        dsimp only [mM]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs with hlt
        · rw [hfl_eq u]; simp [hlt, not_lt.mpr (le_of_lt (hlt.trans hab))]; ring
        · simp
      have hmP_f : mP (flow (x, t)) = (1 - t.1 * θ) * mP x.1 := by
        dsimp only [mP]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs with hgt
        · rw [hfl_eq u]; simp [hgt]; ring
        · simp
      have hxv_f : flow (x, t) v = x.1 v := by
        rw [hfl_eq v]; simp [hfv, not_lt.mpr (le_of_lt hab)]
      rw [← hfp, hmM_f, hmP_f, hxv_f]
      have h1 := hF_split x.1
      have : sM x.1 ≠ 0 := ne_of_gt hsMp
      field_simp
      rw [← h1]
      ring
    have hθ_ub : t.1 * θ ≤ (F x.1 - a) * sM x.1 / (mP x.1 * sM x.1 - mM x.1 * sP x.1) :=
      calc t.1 * θ ≤ 1 * θ := mul_le_mul_of_nonneg_right t.2.2 hθ0
        _ = θ := one_mul θ
        _ ≤ _ := min_le_right _ _
    have hF_ge : a ≤ F (flow (x, t)) := by
      rw [hF_val]
      have : t.1 * θ * (mP x.1 * sM x.1 - mM x.1 * sP x.1) / sM x.1 ≤ F x.1 - a := by
        rw [div_le_iff₀ hsMp]
        have := (le_div_iff₀ hden).mp hθ_ub
        linarith
      linarith
    have hF_le : F (flow (x, t)) ≤ b := by
      rw [hF_val]
      have : 0 ≤ t.1 * θ * (mP x.1 * sM x.1 - mM x.1 * sP x.1) / sM x.1 :=
        div_nonneg (mul_nonneg htθ0 (le_of_lt hden)) (le_of_lt hsMp)
      linarith [x.2.2.2]
    obtain ⟨σ, hσK, hσx⟩ := x.2.1.2.2
    refine ⟨⟨fun u => ?_, hsum, ⟨σ, hσK, fun u hu => ?_⟩⟩, hF_ge, hF_le⟩
    · rw [hfl_eq u]; split_ifs
      · exact mul_nonneg (by linarith) (x.2.1.1 u)
      · exact mul_nonneg (add_nonneg zero_le_one (div_nonneg (mul_nonneg htθ0 (le_of_lt hsPp))
          (le_of_lt hsMp))) (x.2.1.1 u)
      · exact x.2.1.1 u
    · rw [hfl_eq u] at hu; split_ifs at hu
      · exact hσx u (pos_of_mul_pos_right hu (by linarith))
      · exact hσx u (pos_of_mul_pos_right hu (add_nonneg zero_le_one
          (div_nonneg (mul_nonneg htθ0 (le_of_lt hsPp)) (le_of_lt hsMp))))
      · exact hσx u hu
  have hflow_end_AC : ∀ x : B, flow (x, ⟨1, zero_le_one, le_rfl⟩) ∈ AC := by
    intro x
    refine ⟨hflow_mem_B (x, ⟨1, zero_le_one, le_rfl⟩), ?_⟩
    by_cases h0 : sP x.1 = 0 ∨ sM x.1 = 0
    · rcases h0 with hsp | hsm
      · exact Or.inr (by simpa [flow, hsp] using hsp)
      · by_contra hno
        have hsp_pos : 0 < sP x.1 := lt_of_le_of_ne (hsP_nonneg x.2.1.1) fun he =>
          hno (Or.inr (by simpa [flow, hsm] using he.symm))
        linarith [hsM_pos_of_sP_pos x.2 hsp_pos]
    push Not at h0
    have hsPp : 0 < sP x.1 := lt_of_le_of_ne (hsP_nonneg x.2.1.1) (Ne.symm h0.1)
    have ⟨hsMp, hden, _, _⟩ := hflow_bounds x ⟨1, zero_le_one, le_rfl⟩ hsPp
    set θ := min 1 ((F x.1 - a) * sM x.1 / (mP x.1 * sM x.1 - mM x.1 * sP x.1))
    by_cases hmin : 1 ≤ (F x.1 - a) * sM x.1 / (mP x.1 * sM x.1 - mM x.1 * sP x.1)
    · right
      have hθ : θ = 1 := min_eq_left hmin
      exact (hsP_zero_iff (hflow_mem_B (x, ⟨1, zero_le_one, le_rfl⟩)).1.1).mpr fun u hu => by
        simp [flow, h0.1, h0.2, θ, hθ, hu]
    · left
      have hθ : θ = (F x.1 - a) * sM x.1 / (mP x.1 * sM x.1 - mM x.1 * sP x.1) :=
        min_eq_right (le_of_not_ge hmin)
      have hfl_eq : ∀ u, flow (x, ⟨1, zero_le_one, le_rfl⟩) u =
          if b < f u then (1 - θ) * x.1 u
          else if f u < a then (1 + θ * sP x.1 / sM x.1) * x.1 u
          else x.1 u := fun u => by simp [flow, h0.1, h0.2, θ]
      have hfp := hF_split (flow (x, ⟨1, zero_le_one, le_rfl⟩))
      have hmM_f : mM (flow (x, ⟨1, zero_le_one, le_rfl⟩)) =
          (1 + θ * sP x.1 / sM x.1) * mM x.1 := by
        dsimp only [mM]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs with hlt
        · rw [hfl_eq u]; simp [hlt, not_lt.mpr (le_of_lt (hlt.trans hab))]; ring
        · simp
      have hmP_f : mP (flow (x, ⟨1, zero_le_one, le_rfl⟩)) = (1 - θ) * mP x.1 := by
        dsimp only [mP]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs with hgt
        · rw [hfl_eq u]; simp [hgt]; ring
        · simp
      have hxv_f : flow (x, ⟨1, zero_le_one, le_rfl⟩) v = x.1 v := by
        rw [hfl_eq v]; simp [hfv, not_lt.mpr (le_of_lt hab)]
      rw [← hfp, hmM_f, hmP_f, hxv_f]
      have h1 := hF_split x.1
      have hneM : sM x.1 ≠ 0 := ne_of_gt hsMp
      have hneD : mP x.1 * sM x.1 - mM x.1 * sP x.1 ≠ 0 := ne_of_gt hden
      change (1 + θ * sP x.1 / sM x.1) * mM x.1 + x.1 v * b + (1 - θ) * mP x.1 = a
      rw [hθ]
      have hsub_F : F x.1 - a = mM x.1 + x.1 v * b + mP x.1 - a := by rw [h1]
      rw [hsub_F]
      field_simp
      ring
  have hflow_fix_AC : ∀ (x : B) (t : I), x.1 ∈ AC → flow (x, t) = x.1 := by
    intro x t hxAC
    funext u
    rcases hxAC.2 with hxA | hxsP
    · dsimp only [flow]
      split_ifs <;> simp [hxA]
    · simp [flow, hxsP]
  have hflow_zero : ∀ x : B, flow (x, ⟨0, le_rfl, zero_le_one⟩) = x.1 := by
    intro x; funext u; dsimp only [flow]; split_ifs <;> simp
  have hflow_dist_le : ∀ (p : B × I) (u : V), |flow p u - p.1.1 u| ≤ sP p.1.1 := by
    intro ⟨x, t⟩ u
    by_cases h0 : sP x.1 = 0 ∨ sM x.1 = 0
    · simp [flow, h0, hsP_nonneg x.2.1.1]
    push Not at h0
    have hsPp : 0 < sP x.1 := lt_of_le_of_ne (hsP_nonneg x.2.1.1) (Ne.symm h0.1)
    have ⟨hsMp, _, hθ0, hθ1⟩ := hflow_bounds x t hsPp
    set θ := min 1 ((F x.1 - a) * sM x.1 / (mP x.1 * sM x.1 - mM x.1 * sP x.1))
    have htθ0 : 0 ≤ t.1 * θ := mul_nonneg t.2.1 hθ0
    have htθ1 : t.1 * θ ≤ 1 := by nlinarith [t.2.1, t.2.2]
    dsimp only [flow]
    simp only [h0.1, h0.2, or_self, ↓reduceIte]
    split_ifs with hgt hlt
    · have hxle : x.1 u ≤ sP x.1 := hx_le_sP x.2.1.1 u hgt
      have hdiff : (1 - t.1 * θ) * x.1 u - x.1 u = -(t.1 * θ * x.1 u) := by ring
      rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg htθ0 (x.2.1.1 u))]
      exact (mul_le_of_le_one_left (x.2.1.1 u) htθ1).trans hxle
    · have hxle : x.1 u ≤ sM x.1 := hx_le_sM x.2.1.1 u hlt
      have hdiff : (1 + t.1 * θ * sP x.1 / sM x.1) * x.1 u - x.1 u =
          t.1 * θ * sP x.1 * (x.1 u / sM x.1) := by ring
      rw [hdiff, abs_of_nonneg (mul_nonneg (mul_nonneg htθ0 (le_of_lt hsPp))
        (div_nonneg (x.2.1.1 u) (le_of_lt hsMp)))]
      have hrat : x.1 u / sM x.1 ≤ 1 := (div_le_one hsMp).mpr hxle
      calc t.1 * θ * sP x.1 * (x.1 u / sM x.1)
          ≤ t.1 * θ * sP x.1 * 1 := mul_le_mul_of_nonneg_left hrat (mul_nonneg htθ0 (le_of_lt hsPp))
        _ = t.1 * θ * sP x.1 := mul_one _
        _ ≤ 1 * sP x.1 := mul_le_mul_of_nonneg_right htθ1 (le_of_lt hsPp)
        _ = sP x.1 := one_mul _
    · simp [hsP_nonneg x.2.1.1]
  have hflow_cont : Continuous flow := by
    refine continuous_pi fun u => continuous_iff_continuousAt.mpr fun p₀ => ?_
    by_cases hsp : 0 < sP p₀.1.1
    · have hsMp := hsM_pos_of_sP_pos p₀.1.2 hsp
      have hden := hdenom_pos p₀.1.2.1.1 hsp hsMp
      let fRat : B × I → ℝ := fun p =>
        let θ := min 1 ((F p.1.1 - a) * sM p.1.1 / (mP p.1.1 * sM p.1.1 - mM p.1.1 * sP p.1.1))
        if b < f u then (1 - p.2.1 * θ) * p.1.1 u
        else if f u < a then (1 + p.2.1 * θ * sP p.1.1 / sM p.1.1) * p.1.1 u
        else p.1.1 u
      have hev : (fun p => flow p u) =ᶠ[𝓝 p₀] fRat := by
        have h1 : ∀ᶠ p : B × I in 𝓝 p₀, 0 < sP p.1.1 :=
          (hsP_cont.comp (continuous_subtype_val.comp continuous_fst)).continuousAt.eventually
            (Ioi_mem_nhds hsp)
        have h2 : ∀ᶠ p : B × I in 𝓝 p₀, 0 < sM p.1.1 :=
          (hsM_cont.comp (continuous_subtype_val.comp continuous_fst)).continuousAt.eventually
            (Ioi_mem_nhds hsMp)
        filter_upwards [h1, h2] with p hp1 hp2
        simp [flow, fRat, ne_of_gt hp1, ne_of_gt hp2]
      refine ContinuousAt.congr_of_eventuallyEq ?_ hev
      have hF1 : ContinuousAt (fun p : B × I => F p.1.1) p₀ :=
        (hF_cont.comp (continuous_subtype_val.comp continuous_fst)).continuousAt
      have hsM1 : ContinuousAt (fun p : B × I => sM p.1.1) p₀ :=
        (hsM_cont.comp (continuous_subtype_val.comp continuous_fst)).continuousAt
      have hsP1 : ContinuousAt (fun p : B × I => sP p.1.1) p₀ :=
        (hsP_cont.comp (continuous_subtype_val.comp continuous_fst)).continuousAt
      have hmM1 : ContinuousAt (fun p : B × I => mM p.1.1) p₀ :=
        (hmM_cont.comp (continuous_subtype_val.comp continuous_fst)).continuousAt
      have hmP1 : ContinuousAt (fun p : B × I => mP p.1.1) p₀ :=
        (hmP_cont.comp (continuous_subtype_val.comp continuous_fst)).continuousAt
      have hθc : ContinuousAt (fun p : B × I =>
          min 1 ((F p.1.1 - a) * sM p.1.1 / (mP p.1.1 * sM p.1.1 - mM p.1.1 * sP p.1.1))) p₀ :=
        continuousAt_const.min (((hF1.sub continuousAt_const).mul hsM1).div
          ((hmP1.mul hsM1).sub (hmM1.mul hsP1)) (ne_of_gt hden))
      have ht1 : ContinuousAt (fun p : B × I => p.2.1) p₀ :=
        (continuous_subtype_val.comp continuous_snd).continuousAt
      have hxu : ContinuousAt (fun p : B × I => p.1.1 u) p₀ :=
        ((continuous_apply u).comp (continuous_subtype_val.comp continuous_fst)).continuousAt
      dsimp only [fRat]
      split_ifs
      · exact (continuousAt_const.sub (ht1.mul hθc)).mul hxu
      · exact (continuousAt_const.add (((ht1.mul hθc).mul hsP1).div hsM1 (ne_of_gt hsMp))).mul hxu
      · exact hxu
    · have hsp0 : sP p₀.1.1 = 0 := le_antisymm (not_lt.mp hsp) (hsP_nonneg p₀.1.2.1.1)
      have hfl0 : flow p₀ u = p₀.1.1 u := by simp [flow, hsp0]
      rw [ContinuousAt, hfl0, Metric.tendsto_nhds]
      intro ε hε
      have h1 : ∀ᶠ p : B × I in 𝓝 p₀, sP p.1.1 < ε / 2 := by
        have hc := (hsP_cont.comp (continuous_subtype_val.comp continuous_fst)).continuousAt (x := p₀)
        exact hc.eventually (Iio_mem_nhds (by change sP p₀.1.1 < ε / 2; rw [hsp0]; linarith))
      have h2 : ∀ᶠ p : B × I in 𝓝 p₀, |p.1.1 u - p₀.1.1 u| < ε / 2 := by
        have hc := ((continuous_apply u).comp (continuous_subtype_val.comp continuous_fst)).continuousAt (x := p₀)
        filter_upwards [Metric.tendsto_nhds.mp hc (ε / 2) (by linarith)] with p hp
        simpa [Real.dist_eq] using hp
      filter_upwards [h1, h2] with p hp1 hp2
      rw [Real.dist_eq]
      have hd := hflow_dist_le p u
      have htr := abs_sub_le (flow p u) (p.1.1 u) (p₀.1.1 u)
      linarith
  -- Step 4: Assemble g, h, H
  let g : B → Quot r := fun x => e.symm ⟨flow (x, ⟨1, zero_le_one, le_rfl⟩), hflow_end_AC x⟩
  let h : Quot r → B := fun z => ⟨(e z).1, (e z).2.1⟩
  let H : B × I → B := fun p => ⟨flow p, hflow_mem_B p⟩
  refine ⟨att, hatt_cont, fun _ _ => rfl, g, h, H, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact e.symm.continuous.comp
      (Continuous.subtype_mk (hflow_cont.comp (continuous_id.prodMk continuous_const)) _)
  · exact Continuous.subtype_mk (continuous_subtype_val.comp e.continuous) _
  · exact Continuous.subtype_mk hflow_cont _
  · intro z
    dsimp only [g, h]
    have hfix : flow (⟨(e z).1, (e z).2.1⟩, ⟨1, zero_le_one, le_rfl⟩) = (e z).1 :=
      hflow_fix_AC ⟨(e z).1, (e z).2.1⟩ ⟨1, zero_le_one, le_rfl⟩ (e z).2
    have hsub : (⟨flow (⟨(e z).1, (e z).2.1⟩, ⟨1, zero_le_one, le_rfl⟩),
        hflow_end_AC ⟨(e z).1, (e z).2.1⟩⟩ : AC) = e z := Subtype.ext hfix
    rw [hsub, e.symm_apply_apply]
  · intro x; exact Subtype.ext (hflow_zero x)
  · intro x
    apply Subtype.ext
    change flow (x, ⟨1, zero_le_one, le_rfl⟩) = (e (e.symm ⟨flow (x, ⟨1, zero_le_one, le_rfl⟩), hflow_end_AC x⟩)).1
    rw [e.apply_symm_apply]
  · intro x hxA
    have hxAC : x.1 ∈ AC := ⟨x.2, Or.inl hxA.2⟩
    have he_inl : e (Quot.mk r (Sum.inl ⟨x.1, hxA⟩)) = ⟨x.1, hxAC⟩ := rfl
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [g]
      have hsub : (⟨flow (x, ⟨1, zero_le_one, le_rfl⟩), hflow_end_AC x⟩ : AC) =
          e (Quot.mk r (Sum.inl ⟨x.1, hxA⟩)) :=
        Subtype.ext (hflow_fix_AC x ⟨1, zero_le_one, le_rfl⟩ hxAC)
      rw [hsub, e.symm_apply_apply]
    · exact Subtype.ext (by change (e (Quot.mk r (Sum.inl ⟨x.1, hxA⟩))).1 = x.1; rw [he_inl])
    · intro t; exact Subtype.ext (hflow_fix_AC x t hxAC)

end MO137214Aux

theorem OMA.solution : type_of% @OMA.S_mo_137214.main :=
  fun V _ _ K hK_down f hf_edge a b hab v hv_mem hfv huniq =>
    MO137214Aux.main_proof V K hK_down f hf_edge a b hab v hv_mem hfv huniq
