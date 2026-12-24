import FormalConjectures.ErdosProblems.«596»
import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.Field.ZMod

section
open Finset SimpleGraph

private lemma c6 {A B : Type*} (G : SimpleGraph (A ⊕ B)) (a a' a'' : A) (b b' b'' : B)
    (ha₁ : a ≠ a') (ha₂ : a ≠ a'') (ha₃ : a' ≠ a'') (hb₁ : b ≠ b') (hb₂ : b ≠ b'') (hb₃ : b' ≠ b'')
    (h₀ : G.Adj (.inl a) (.inr b)) (h₁ : G.Adj (.inl a') (.inr b)) (h₂ : G.Adj (.inl a') (.inr b'))
    (h₃ : G.Adj (.inl a'') (.inr b')) (h₄ : G.Adj (.inl a'') (.inr b'')) (h₅ : G.Adj (.inl a) (.inr b'')) : cycleGraph 6 ⊑ G := by
  let f : Fin 6 → A ⊕ B := ![.inl a, .inr b, .inl a', .inr b', .inl a'', .inr b'']
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro u v huv; fin_cases u <;> fin_cases v
    all_goals first | exact h₀ | exact h₀.symm | exact h₁ | exact h₁.symm | exact h₂ | exact h₂.symm | exact h₃ | exact h₃.symm | exact h₄ | exact h₄.symm | exact h₅ | exact h₅.symm | exact False.elim ((by decide : ¬ (cycleGraph 6).Adj _ _) huv)
  · intro u v huv; fin_cases u <;> fin_cases v
    all_goals simp [f, ha₁, ha₂, ha₃, hb₁, hb₂, hb₃, Ne.symm ha₁, Ne.symm ha₂, Ne.symm ha₃, Ne.symm hb₁, Ne.symm hb₂, Ne.symm hb₃] at huv ⊢

open scoped Classical

private noncomputable def deg {A B : Type*} (R : A → B → Prop) (T : Finset B) (a : A) : ℕ := #(T.filter (R a))
private noncomputable def cnt {A B : Type*} (R : A → B → Prop) (S : Finset A) (T : Finset B) : ℕ := ∑ a ∈ S, deg R T a

private lemma cnt_swap {A B : Type*} (R : A → B → Prop) (S : Finset A) (T : Finset B) :
    cnt R S T = cnt (fun b a => R a b) T S := by simp only [cnt, deg, card_filter]; exact sum_comm

private lemma dense_core {A B : Type*} (R : A → B → Prop) (d : ℕ) (S : Finset A) (T : Finset B) (h : d * (#S + #T) < cnt R S T) :
    ∃ U V, U.Nonempty ∧ (∀ a ∈ U, d < deg R V a) ∧ (∀ b ∈ V, d < deg (fun b a => R a b) U b) := by
  let P (k : ℕ) := ∃ U V, #U + #V = k ∧ d * k < cnt R U V
  have hex : ∃ k, P k := ⟨#S + #T, S, T, rfl, h⟩
  obtain ⟨U, V, hk, hd⟩ := Nat.find_spec hex
  have hmin X Y (hxy : #X + #Y < Nat.find hex) : cnt R X Y ≤ d * (#X + #Y) := by by_contra! hc; exact Nat.find_min hex hxy ⟨X, Y, rfl, hc⟩
  refine ⟨U, V, by_contra fun hu => by simp [not_nonempty_iff_eq_empty.1 hu, cnt] at hd, fun a ha => ?_, fun b hb => ?_⟩
  · have hn := card_erase_add_one ha; have hb := hmin (U.erase a) V (by omega)
    have he : cnt R (U.erase a) V + deg R V a = cnt R U V := sum_erase_add _ _ ha
    rw [← hk, ← he, ← hn, show #(U.erase a) + 1 + #V = (#(U.erase a) + #V) + 1 by omega, Nat.mul_add, Nat.mul_one] at hd; omega
  · have hn := card_erase_add_one hb; have hh := hmin U (V.erase b) (by omega)
    rw [cnt_swap] at hh hd
    have he : cnt (fun b a => R a b) (V.erase b) U + deg (fun b a => R a b) U b = cnt (fun b a => R a b) V U := sum_erase_add _ _ hb
    rw [← hk, ← he, ← hn, ← Nat.add_assoc, Nat.mul_add, Nat.mul_one] at hd; omega

private lemma emb_nb {A B : Type*} (R : A → B → Prop) (T : Finset B) (a : A) (d : ℕ) (h : d ≤ deg R T a) :
    ∃ f : Fin d ↪ B, ∀ i, f i ∈ T ∧ R a (f i) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (by simpa [deg] using h : Fintype.card (Fin d) ≤ Fintype.card ↥(T.filter (R a)))
  exact ⟨f.trans (.subtype _), fun i => mem_filter.1 (f i).2⟩

private lemma er_deg {A B : Type*} (R : A → B → Prop) (T : Finset B) (a : A) (b : B) (d : ℕ) (h : d < deg R T a) :
    d ≤ deg R (T.erase b) a := by
  have he : (T.erase b).filter (R a) = (T.filter (R a)).erase b := by ext x; simp [and_comm, and_left_comm]
  simp only [deg, he] at h ⊢; have := pred_card_le_card_erase (s := T.filter (R a)) (a := b); omega

private lemma sextuple {A B : Type*} [Fintype B] (R : A → B → Prop) (d : ℕ) (U : Finset A) (V : Finset B) (hU : U.Nonempty)
    (hl : ∀ a ∈ U, d < deg R V a) (hr : ∀ b ∈ V, d < deg (fun b a => R a b) U b) (hcard : Fintype.card B < d ^ 3)
    (hrect : ∀ a a' b b', R a b → R a' b → R a b' → R a' b' → a = a' ∨ b = b') :
    ∃ a a' a'' b b' b'', a ≠ a' ∧ a ≠ a'' ∧ a' ≠ a'' ∧ b ≠ b' ∧ b ≠ b'' ∧ b' ≠ b'' ∧
      R a b ∧ R a' b ∧ R a' b' ∧ R a'' b' ∧ R a'' b'' ∧ R a b'' := by
  obtain ⟨a, ha⟩ := hU; obtain ⟨f, hf⟩ := emb_nb R V a d (hl a ha).le
  choose g hg using fun i : Fin d => emb_nb (fun b a => R a b) (U.erase a) (f i) d (er_deg _ U (f i) a d (hr _ (hf i).1))
  choose t ht using fun i j : Fin d => emb_nb R (V.erase (f i)) (g i j) d (er_deg R V (g i j) (f i) d (hl _ (mem_erase.1 (hg i j).1).2))
  let ep : Fin d × Fin d × Fin d → B := fun w => t w.1 w.2.1 w.2.2
  have hnot : ¬ Function.Injective ep := fun hinj => by
    have hc := Fintype.card_le_of_injective ep hinj; simp only [Fintype.card_prod, Fintype.card_fin] at hc
    exact (not_le_of_gt hcard) (by simpa [pow_succ, Nat.mul_assoc] using hc)
  obtain ⟨⟨i, j, k⟩, ⟨i', j', k'⟩, heq, hw⟩ := Function.not_injective_iff.1 hnot
  change t i j k = t i' j' k' at heq
  have hba := (hf i).2; have hba' := (hf i').2; have hbg := (hg i j).2; have hbg' := (hg i' j').2
  have htg := (ht i j k).2; have htg' := (ht i' j' k').2; rw [← heq] at htg'
  have hag := (mem_erase.1 (hg i j).1).1; have hag' := (mem_erase.1 (hg i' j').1).1
  have htb := (mem_erase.1 (ht i j k).1).1; have htb' : t i j k ≠ f i' := heq.symm ▸ (mem_erase.1 (ht i' j' k').1).1
  have hi : i ≠ i' := fun hi => by
    subst i'; have := (g i).injective ((hrect _ _ _ _ hbg hbg' htg htg').resolve_right htb.symm); subst j'
    have := (t i j).injective heq; subst k'; exact hw rfl
  have hbb : f i ≠ f i' := fun h => hi (f.injective h)
  have hgg : g i j ≠ g i' j' := fun h => by rw [← h] at hbg'; exact hag ((hrect _ _ _ _ hbg hba hbg' hba').resolve_right hbb)
  exact ⟨a, g i j, g i' j', f i, t i j k, f i', hag.symm, hag'.symm, hgg, htb.symm, hbb, htb', hba, hbg, htg, htg', hbg', hba'⟩

private def bip {A B : Type*} (R : A → B → Prop) : SimpleGraph (A ⊕ B) where
  Adj | .inl a, .inr b => R a b | .inr b, .inl a => R a b | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x => by cases x <;> exact id⟩

private def inc {F : Type*} [Field F] (a b : F × F) : Prop := a.2 = b.1 * a.1 + b.2

private lemma inc_rect {F : Type*} [Field F] (a a' b b' : F × F)
    (hab : inc a b) (ha'b : inc a' b) (hab' : inc a b') (ha'b' : inc a' b') : a = a' ∨ b = b' := by
  unfold inc at hab ha'b hab' ha'b'
  by_cases hx : a.1 = a'.1
  · exact Or.inl (Prod.ext hx (by rw [hab, ha'b, hx]))
  · have hs := sub_eq_zero.1 ((mul_eq_zero.1 (by linear_combination -hab + hab' + ha'b - ha'b' : (b.1 - b'.1) * (a.1 - a'.1) = 0)).resolve_right (sub_ne_zero.2 hx))
    exact Or.inr (Prod.ext hs (by rw [hs] at hab; exact add_left_cancel (hab.symm.trans hab')))

private lemma free4 {A B : Type*} (R : A → B → Prop) (hrect : ∀ a a' b b', R a b → R a' b → R a b' → R a' b' → a = a' ∨ b = b') :
    (cycleGraph 4).Free (bip R) := by
  rintro ⟨f⟩
  have h01 : (bip R).Adj (f 0) (f 1) := f.toHom.map_adj (show (cycleGraph 4).Adj 0 1 by decide)
  have h12 : (bip R).Adj (f 1) (f 2) := f.toHom.map_adj (show (cycleGraph 4).Adj 1 2 by decide)
  have h23 : (bip R).Adj (f 2) (f 3) := f.toHom.map_adj (show (cycleGraph 4).Adj 2 3 by decide)
  have h30 : (bip R).Adj (f 3) (f 0) := f.toHom.map_adj (show (cycleGraph 4).Adj 3 0 by decide)
  have h02 : f 0 ≠ f 2 := f.injective.ne (by decide); have h13 : f 1 ≠ f 3 := f.injective.ne (by decide)
  cases e0 : f 0 <;> cases e1 : f 1 <;> rw [e0, e1] at h01 <;> simp only [bip] at h01
  all_goals cases e2 : f 2 <;> rw [e1, e2] at h12 <;> simp only [bip] at h12
  all_goals cases e3 : f 3 <;> rw [e2, e3] at h23 <;> simp only [bip] at h23
  all_goals rw [e3, e0] at h30; simp only [bip] at h30; simp only [e0, e2, e1, e3] at h02 h13
  · exact (hrect _ _ _ _ h01 h12 h30 h23).elim (fun h => h02 (congrArg Sum.inl h)) (fun h => h13 (congrArg Sum.inr h))
  · exact (hrect _ _ _ _ h01 h30 h12 h23).elim (fun h => h13 (congrArg Sum.inl h)) (fun h => h02 (congrArg Sum.inr h))

theorem OMA.solution : type_of% @Erdos596.erdos_596.variants.C4_C6_finite_ramsey := fun r hr => by
  let d := (16 * r) ^ 2
  obtain ⟨p, hp, hp₁, hp₂⟩ := Nat.exists_prime_lt_and_le_two_mul (4 * r * d) (by dsimp [d]; positivity)
  haveI : Fact p.Prime := ⟨hp⟩
  let F := ZMod p; let A := F × F; let H : SimpleGraph (A ⊕ A) := bip inc
  have hc : Fintype.card A = p * p := by simp [A, F, ZMod.card]
  have hd : p * p < d ^ 3 := by
    have hsq := Nat.mul_le_mul hp₂ hp₂; have hdpos : 0 < d := by dsimp [d]; positivity
    calc p * p ≤ (8 * r * d) * (8 * r * d) := by convert hsq using 1; ring
      _ = (8 * r) ^ 2 * d ^ 2 := by ring
      _ < d * d ^ 2 := Nat.mul_lt_mul_of_pos_right (by dsimp [d]; nlinarith) (pow_pos hdpos 2)
      _ = d ^ 3 := by ring
  refine ⟨A ⊕ A, H, free4 inc inc_rect, fun C hC => ?_⟩
  · let Q (i : Fin r) (a b : A) := (C i).Adj (.inl a) (.inr b)
    have hcover (a b : A) (hab : inc a b) : ∃ i, Q i a b := by have hh : H.Adj (.inl a) (.inr b) := hab; rwa [hC.1, iSup_adj] at hh
    have hsub (i : Fin r) : C i ≤ H := hC.1.symm ▸ le_iSup C i
    have hdeg (a : A) : deg inc univ a = p := by
      simp only [deg]
      exact (card_bij' (t := (univ : Finset F)) (fun b _ => b.1) (fun s _ => (s, a.2 - s * a.1)) (fun _ _ => mem_univ _)
        (fun s _ => by simp [inc, add_sub_cancel]) (fun b hb => Prod.ext rfl (by dsimp; rw [(mem_filter.1 hb).2, add_sub_cancel_left])) fun _ _ => rfl).trans (by simp [F, ZMod.card])
    have htotal : cnt (A := A) inc univ univ = p * p * p := by simp [cnt, hdeg, hc]
    have hcov : cnt inc (univ : Finset A) univ ≤ ∑ i, cnt (Q i) univ univ := by
      simp only [cnt, deg, card_filter]; conv_rhs => rw [sum_comm]
      refine sum_le_sum fun a _ => ?_; conv_rhs => rw [sum_comm]
      refine sum_le_sum fun b _ => ?_; split_ifs with h
      · obtain ⟨i, hi⟩ := hcover a b h; simpa only [if_pos hi] using single_le_sum (f := fun j : Fin r => if Q j a b then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_univ i)
      · exact Nat.zero_le _
    have hlarge : ∃ i, d * (#(univ : Finset A) + #(univ : Finset A)) < cnt (Q i) univ univ := by
      by_contra! h
      have hsum := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin r))) => h i
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hc] at hsum
      have hbound : r * (d * (p * p + p * p)) < p * p * p := calc
        _ = (2 * r * d) * (p * p) := by ring
        _ ≤ (4 * r * d) * (p * p) := by gcongr; omega
        _ < p * (p * p) := Nat.mul_lt_mul_of_pos_right hp₁ (Nat.mul_pos hp.pos hp.pos)
        _ = p * p * p := by ring
      exact (not_le_of_gt hbound) ((htotal ▸ hcov).trans hsum)
    obtain ⟨i, hi⟩ := hlarge
    obtain ⟨U, V, hU, hl, hr'⟩ := dense_core (Q i) d univ univ hi
    obtain ⟨a, a', a'', b, b', b'', ha₁, ha₂, ha₃, hb₁, hb₂, hb₃, h₀, h₁, h₂, h₃, h₄, h₅⟩ :=
      sextuple (Q i) d U V hU hl hr' (hc ▸ hd) fun a a' b b' h1 h2 h3 h4 => inc_rect a a' b b' (hsub i h1) (hsub i h2) (hsub i h3) (hsub i h4)
    exact ⟨i, c6 (C i) a a' a'' b b' b'' ha₁ ha₂ ha₃ hb₁ hb₂ hb₃ h₀ h₁ h₂ h₃ h₄ h₅⟩

end
