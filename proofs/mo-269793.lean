import OMAStatements.S_mo_269793
import Mathlib

namespace L269
open OMA.S_mo_269793

variable {k : ℕ} [NeZero k]

def mem (X : Tube k) (p : ZMod k) : Prop := (p - X.1).val < (X.2 : ℕ)

lemma valc {n : ℕ} (x : ZMod k) (h : x = (n : ZMod k)) (hn : n < k) : x.val = n := by
  subst h; exact ZMod.val_cast_of_lt hn

lemma rep (a : ZMod k) : ((a.val : ℕ) : ZMod k) = a := ZMod.natCast_zmod_val a

lemma memSelf (X : Tube k) : mem X X.1 := by
  unfold mem; simp [X.2.pos]

lemma mkExt (X Y : Tube k) (h1 : (X.1 - 1 - Y.1).val < (Y.2 : ℕ))
    (h2 : (Y.2 : ℕ) ≤ (X.2 : ℕ) + (X.1 - 1 - Y.1).val) : HasExt X Y := by
  refine ⟨(Y.2 : ℕ) - (X.1 - 1 - Y.1).val, by omega, by omega, ?_, ?_⟩
  · simp only [tau]; omega
  · simp only [tau]
    rw [Nat.cast_sub h1.le, rep]; ring

lemma ltk (X : Tube k) (h : ¬ HasExt X X) : (X.2 : ℕ) < k := by
  have hk := NeZero.pos k
  by_contra hc; push_neg at hc
  apply h
  refine ⟨(X.2:ℕ) + 1 - k, by omega, by omega, by simp only [tau]; omega, ?_⟩
  simp only [tau]; rw [Nat.cast_sub (by omega)]; push_cast; rw [ZMod.natCast_self]; ring

lemma notpred (X : Tube k) (hX : (X.2:ℕ) < k) : ¬ mem X (X.1 - 1) := by
  have hk := NeZero.pos k
  unfold mem
  rw [valc (n := k - 1) _ ?_ (by omega)]
  · omega
  · rw [Nat.cast_sub (by omega : 1 ≤ k), ZMod.natCast_self]; push_cast; ring

lemma pred (Y : Tube k) (p : ZMod k) (hp : mem Y p) (hne : p ≠ Y.1) : mem Y (p - 1) := by
  unfold mem at *
  have h0 : (p - Y.1).val ≠ 0 := by
    intro h; apply hne; rw [ZMod.val_eq_zero, sub_eq_zero] at h; exact h
  have hlt := ZMod.val_lt (p - Y.1)
  rw [valc (n := (p - Y.1).val - 1) _ ?_ (by omega)]
  · omega
  · rw [Nat.cast_sub (by omega), rep]; push_cast; ring

lemma off (Z X : Tube k) (hX : (X.2:ℕ) < k) (hsub : ∀ q, mem Z q → mem X q) (j : ℕ)
    (hj : j < (Z.2:ℕ)) : (Z.1 + (j : ZMod k) - X.1).val = (Z.1 - X.1).val + j := by
  have hu := ZMod.val_lt (Z.1 - X.1)
  by_cases h : (Z.1 - X.1).val + j < k
  · apply valc _ _ h
    push_cast; rw [rep]; ring
  · exfalso
    have hm : mem Z (Z.1 + ((k - 1 - (Z.1 - X.1).val : ℕ) : ZMod k)) := by
      unfold mem
      rw [valc (n := k - 1 - (Z.1 - X.1).val) _ (by ring) (by omega)]
      omega
    have h2 := hsub _ hm
    unfold mem at h2
    have e : (Z.1 - X.1).val + (k - 1 - (Z.1 - X.1).val) = k - 1 := by omega
    rw [valc (n := k - 1) _ ?_ (by omega)] at h2
    · omega
    · have e' : ((k - 1 : ℕ) : ZMod k) = (((Z.1 - X.1).val : ℕ) : ZMod k)
          + ((k - 1 - (Z.1 - X.1).val : ℕ) : ZMod k) := by rw [← Nat.cast_add, e]
      rw [e', rep]; ring

lemma start (X Y : Tube k) (hX : (X.2:ℕ) < k) (hY : (Y.2:ℕ) < k) (hne : ¬ HasExt X Y)
    (hm : mem Y X.1) : (∀ q, mem X q → mem Y q) ∨ (∀ q, mem Y q → mem X q) := by
  unfold mem at hm
  by_cases h1 : (X.1 - Y.1).val + (X.2:ℕ) ≤ (Y.2:ℕ)
  · left; intro q hq; unfold mem at *
    rw [valc (n := (q - X.1).val + (X.1 - Y.1).val) _ ?_ (by omega)]
    · omega
    · push_cast; rw [rep, rep]; ring
  · by_cases h0 : (X.1 - Y.1).val = 0
    · right; intro q hq; unfold mem at *
      have h0' := h0
      rw [ZMod.val_eq_zero, sub_eq_zero] at h0
      rw [h0]; omega
    · exfalso; apply hne
      have e : (X.1 - 1 - Y.1).val = (X.1 - Y.1).val - 1 :=
        valc _ (by rw [Nat.cast_sub (by omega), rep]; push_cast; ring) (by omega)
      apply mkExt <;> rw [e] <;> omega

lemma lam (X Y : Tube k) (hX : (X.2:ℕ) < k) (hY : (Y.2:ℕ) < k) (h1 : ¬ HasExt X Y)
    (h2 : ¬ HasExt Y X) (p : ZMod k) (hpX : mem X p) (hpY : mem Y p) :
    (∀ q, mem X q → mem Y q) ∨ (∀ q, mem Y q → mem X q) := by
  unfold mem at hpX hpY
  by_cases hij : (p - X.1).val ≤ (p - Y.1).val
  · apply start X Y hX hY h1
    unfold mem
    rw [valc (n := (p - Y.1).val - (p - X.1).val) _ ?_ (by omega)]
    · omega
    · rw [Nat.cast_sub hij, rep, rep]; ring
  · have hm : mem X Y.1 := by
      unfold mem
      rw [valc (n := (p - X.1).val - (p - Y.1).val) _ ?_ (by omega)]
      · omega
      · rw [Nat.cast_sub (by omega), rep, rep]; ring
    rcases start Y X hY hX h2 hm with h | h
    · right; exact h
    · left; exact h

lemma startEq (Z X : Tube k) (hX : (X.2:ℕ) < k) (hsub : ∀ q, mem Z q → mem X q)
    (hm : mem Z X.1) : Z.1 = X.1 := by
  by_contra hne
  exact notpred X hX (hsub _ (pred Z X.1 hm (Ne.symm hne)))

lemma eqOf (X Y : Tube k) (hX : (X.2:ℕ) < k) (hY : (Y.2:ℕ) < k)
    (h1 : ∀ q, mem X q → mem Y q) (h2 : ∀ q, mem Y q → mem X q) : X = Y := by
  have hs : X.1 = Y.1 := startEq X Y hY h1 (h2 _ (memSelf Y))
  have hl : (X.2 : ℕ) = (Y.2 : ℕ) := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have hm : mem Y (X.1 + ((X.2 : ℕ) : ZMod k)) := by
        unfold mem; rw [valc (n := (X.2:ℕ)) _ (by rw [hs]; ring) hX]; exact h
      have := h2 _ hm
      unfold mem at this
      rw [valc (n := (X.2:ℕ)) _ (by ring) hX] at this
      omega
    · have hm : mem X (Y.1 + ((Y.2 : ℕ) : ZMod k)) := by
        unfold mem; rw [valc (n := (Y.2:ℕ)) _ (by rw [hs]; ring) hY]; exact h
      have := h1 _ hm
      unfold mem at this
      rw [valc (n := (Y.2:ℕ)) _ (by ring) hY] at this
      omega
  exact Prod.ext hs (PNat.coe_injective hl)


lemma priv (S : Finset (Tube k)) (hS : ∀ X ∈ S, ∀ Y ∈ S, ¬ HasExt X Y) (X : Tube k)
    (hXS : X ∈ S) : ∃ p, mem X p ∧ ∀ Y ∈ S, mem Y p → ∀ q, mem X q → mem Y q := by
  have hlt : ∀ Y ∈ S, (Y.2:ℕ) < k := fun Y hY => ltk Y (hS Y hY Y hY)
  have hXk := hlt X hXS
  by_contra hcon
  push_neg at hcon
  have cov : ∀ p, mem X p → ∃ Y ∈ S, mem Y p ∧ (∀ q, mem Y q → mem X q) ∧
      ¬ (∀ q, mem X q → mem Y q) := by
    intro p hp
    obtain ⟨Y, hY, hpY, q, hqX, hqY⟩ := hcon p hp
    rcases lam X Y hXk (hlt Y hY) (hS X hXS Y hY) (hS Y hY X hXS) p hp hpY with h | h
    · exact absurd (h q hqX) hqY
    · exact ⟨Y, hY, hpY, h, fun h' => hqY (h' q hqX)⟩
  have key : ∀ t, t < (X.2:ℕ) → ∃ Y ∈ S, Y.1 = X.1 ∧ t < (Y.2:ℕ) ∧
      (∀ q, mem Y q → mem X q) ∧ ¬ (∀ q, mem X q → mem Y q) := by
    intro t
    induction t with
    | zero =>
      intro _
      obtain ⟨Y, hY, hpY, hsub, hns⟩ := cov X.1 (memSelf X)
      exact ⟨Y, hY, startEq Y X hXk hsub hpY, Y.2.pos, hsub, hns⟩
    | succ t ih =>
      intro ht
      obtain ⟨Y, hY, hYs, htY, hsub, hns⟩ := ih (by omega)
      by_cases h' : t + 1 < (Y.2:ℕ)
      · exact ⟨Y, hY, hYs, h', hsub, hns⟩
      · have hYl : (Y.2:ℕ) = t + 1 := by omega
        have hpX : mem X (X.1 + ((t+1 : ℕ) : ZMod k)) := by
          unfold mem; rw [valc (n := t+1) _ (by ring) (by omega)]; exact ht
        have hpY : ¬ mem Y (X.1 + ((t+1 : ℕ) : ZMod k)) := by
          unfold mem; rw [hYs, valc (n := t+1) _ (by ring) (by omega)]; omega
        obtain ⟨Z, hZ, hpZ, hZsub, hZns⟩ := cov _ hpX
        by_cases hshare : ∃ r, mem Y r ∧ mem Z r
        · obtain ⟨r, hrY, hrZ⟩ := hshare
          rcases lam Y Z (hlt Y hY) (hlt Z hZ) (hS Y hY Z hZ) (hS Z hZ Y hY) r hrY hrZ with h | h
          · have hXZ : mem Z X.1 := by rw [← hYs]; exact h _ (memSelf Y)
            have hZs : Z.1 = X.1 := startEq Z X hXk hZsub hXZ
            refine ⟨Z, hZ, hZs, ?_, hZsub, hZns⟩
            unfold mem at hpZ
            rw [hZs, valc (n := t+1) _ (by ring) (by omega)] at hpZ
            exact hpZ
          · exact absurd (h _ hpZ) hpY
        · push_neg at hshare
          exfalso
          have hZX : mem X Z.1 := hZsub _ (memSelf Z)
          have hu1 : t + 1 ≤ (Z.1 - X.1).val := by
            by_contra hc
            apply hshare Z.1 _ (memSelf Z)
            unfold mem; rw [hYs]; omega
          have hu2 : (Z.1 - X.1).val ≤ t + 1 := by
            have hj := hpZ
            unfold mem at hj
            have := off Z X hXk hZsub _ hj
            rw [rep] at this
            have e2 : (Z.1 + (X.1 + ((t + 1 : ℕ) : ZMod k) - Z.1) - X.1).val = t + 1 :=
              valc _ (by ring) (by omega)
            omega
          apply hS Z hZ Y hY
          have e3 : (Z.1 - 1 - Y.1).val = t := by
            apply valc _ _ (by omega)
            rw [hYs]
            have : Z.1 - X.1 = ((t + 1 : ℕ) : ZMod k) := by
              rw [← rep (Z.1 - X.1)]; congr 1; omega
            have e4 : Z.1 - 1 - X.1 = (Z.1 - X.1) - 1 := by ring
            rw [e4, this]; push_cast; ring
          apply mkExt <;> rw [e3]
          · omega
          · have := Z.2.pos; omega
  obtain ⟨Y, hY, hYs, hlY, _, hns⟩ := key ((X.2:ℕ) - 1) (by have := X.2.pos; omega)
  apply hns
  intro q hq
  unfold mem at *
  rw [hYs]; omega

lemma uncov (S : Finset (Tube k)) (hS : ∀ X ∈ S, ∀ Y ∈ S, ¬ HasExt X Y) :
    ∃ q, ∀ Y ∈ S, ¬ mem Y q := by
  have hlt : ∀ Y ∈ S, (Y.2:ℕ) < k := fun Y hY => ltk Y (hS Y hY Y hY)
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨0, by simp [h]⟩
  obtain ⟨X, hXS, hmax⟩ := S.exists_max_image (fun Y => (Y.2 : ℕ)) h
  refine ⟨X.1 - 1, fun Y hY hq => ?_⟩
  by_cases hshare : ∃ r, mem X r ∧ mem Y r
  · obtain ⟨r, hrX, hrY⟩ := hshare
    rcases lam X Y (hlt X hXS) (hlt Y hY) (hS X hXS Y hY) (hS Y hY X hXS) r hrX hrY with h | h
    · by_cases hu : (X.1 - Y.1).val = 0
      · rw [ZMod.val_eq_zero, sub_eq_zero] at hu
        rw [hu] at hq; exact notpred Y (hlt Y hY) hq
      · have hXk := hlt X hXS
        have hpos := X.2.pos
        have e := off X Y (hlt Y hY) h ((X.2:ℕ) - 1) (by omega)
        have hm := h _ (show mem X (X.1 + (((X.2:ℕ) - 1 : ℕ) : ZMod k)) from by
          unfold mem; rw [valc (n := (X.2:ℕ) - 1) _ (by ring) (by omega)]; omega)
        unfold mem at hm; rw [e] at hm
        have := hmax Y hY; omega
    · exact notpred X (hlt X hXS) (h _ hq)
  · push_neg at hshare
    apply hS X hXS Y hY
    apply mkExt X Y hq
    by_contra hc; push_neg at hc
    apply hshare X.1 (memSelf X)
    unfold mem at hq ⊢
    rw [valc (n := (X.1 - 1 - Y.1).val + 1) _ (by push_cast; rw [rep]; ring) (by have := hlt Y hY; omega)]
    have := X.2.pos; omega

end L269

theorem OMA.solution : type_of% @OMA.S_mo_269793.main := by
  intro k hk S hS
  have : NeZero k := ⟨hk.ne'⟩
  classical
  obtain ⟨q, hq⟩ := L269.uncov S hS
  have hp := fun X hX => L269.priv S hS X hX
  choose! f hf1 hf2 using hp
  have hlt : ∀ Y ∈ S, (Y.2:ℕ) < k := fun Y hY => L269.ltk Y (hS Y hY Y hY)
  calc S.card ≤ (Finset.univ.erase q).card := by
        apply Finset.card_le_card_of_injOn f
        · intro X hX
          simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
            Set.mem_singleton_iff, true_and]
          intro h; exact hq X hX (h ▸ hf1 X hX)
        · intro X hX Y hY hXY
          have hYX : L269.mem Y (f X) := by rw [hXY]; exact hf1 Y hY
          have hXY' : L269.mem X (f Y) := by rw [← hXY]; exact hf1 X hX
          exact L269.eqOf X Y (hlt X hX) (hlt Y hY) (hf2 X hX Y hY hYX) (hf2 Y hY X hX hXY')
    _ = k - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    _ < k := by omega
