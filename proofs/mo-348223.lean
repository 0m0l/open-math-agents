import OMAStatements.S_mo_348223
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Ring

namespace OMA.S_mo_348223.Sol

private def evalWord {α : Type*} {G : Type*} [Group G] (f : α → G) : GenWord α → G
  | [] => 1
  | (a, true) :: t => f a * evalWord f t
  | (a, false) :: t => (f a)⁻¹ * evalWord f t

private lemma evalWord_append {α : Type*} {G : Type*} [Group G] (f : α → G)
    (u v : GenWord α) : evalWord f (u ++ v) = evalWord f u * evalWord f v := by
  induction u with
  | nil => simp [evalWord]
  | cons p t ih =>
    rcases p with ⟨a, b⟩
    cases b <;> simp [evalWord, ih, mul_assoc]

private def presLift {α : Type*} {R : GenWord α → GenWord α → Prop} {G : Type*} [Group G]
    (f : α → G) (hR : ∀ u v, R u v → evalWord f u = evalWord f v) :
    PresentedGrp α R →* G where
  toFun := Quot.lift (evalWord f) (fun u v h => by
    induction h with
    | rel hr => exact hR _ _ hr
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | mul_left w _ ih => simp [evalWord_append, ih]
    | mul_right w _ ih => simp [evalWord_append, ih]
    | inv_right a b => cases b <;> simp [evalWord])
  map_one' := rfl
  map_mul' x y := Quot.inductionOn x fun u => Quot.inductionOn y fun v =>
    evalWord_append f u v

private lemma presLift_of {α : Type*} {R : GenWord α → GenWord α → Prop} {G : Type*} [Group G]
    (f : α → G) (hR : ∀ u v, R u v → evalWord f u = evalWord f v) (a : α) :
    presLift f hR (PresentedGrp.of a) = f a := by
  change f a * 1 = f a
  exact mul_one _

private lemma presentedGrp_hom_ext {α : Type*} {R : GenWord α → GenWord α → Prop}
    {G : Type*} [Group G] {φ ψ : PresentedGrp α R →* G}
    (h : ∀ a, φ (PresentedGrp.of a) = ψ (PresentedGrp.of a)) : φ = ψ := by
  ext x
  refine Quot.inductionOn x fun w => ?_
  induction w with
  | nil =>
    change φ 1 = ψ 1
    simp
  | cons p t ih =>
    rcases p with ⟨a, b⟩
    let elem (w : GenWord α) : PresentedGrp α R := Quot.mk (PresRel R) w
    have hcons : elem ((a, b) :: t) = elem [(a, b)] * elem t := rfl
    change φ (elem ((a, b) :: t)) = ψ (elem ((a, b) :: t))
    rw [hcons, map_mul, map_mul]
    change φ (elem [(a, b)]) * φ (Quot.mk (PresRel R) t) =
      ψ (elem [(a, b)]) * ψ (Quot.mk (PresRel R) t)
    rw [ih]
    congr 1
    cases b
    · have hinv : elem [(a, false)] = (PresentedGrp.of a)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        exact Quot.sound (PresRel.inv_right a false)
      rw [hinv, map_inv, map_inv, h]
    · exact h a

private lemma symmGen_far {n : Nat} {i j : Fin (n - 1)} (h : far i j) :
    symmGen i * symmGen j = symmGen j * symmGen i :=
  Quot.sound (PresRel.rel (SymmRel.of_braid (BraidRel.far_comm h)))

private lemma symmGen_braid {n : Nat} {i j : Fin (n - 1)} (h : adj i j) :
    symmGen i * symmGen j * symmGen i = symmGen j * symmGen i * symmGen j :=
  Quot.sound (PresRel.rel (SymmRel.of_braid (BraidRel.braid h)))

private lemma symmGen_invol {n : Nat} (i : Fin (n - 1)) :
    symmGen i * symmGen i = 1 :=
  Quot.sound (PresRel.rel (SymmRel.invol i))

private def iotaB (n : Nat) : BraidGroup n →* VirtualBraidGroup n :=
  presLift vbSigma (fun _ _ h => by
    cases h with
    | far_comm hf => exact Quot.sound (PresRel.rel (VBRel.real_far hf))
    | braid ha => exact Quot.sound (PresRel.rel (VBRel.real_braid ha)))

private def iotaS (n : Nat) : SymmGroup n →* VirtualBraidGroup n :=
  presLift vbTau (fun _ _ h => by
    cases h with
    | of_braid hb =>
      cases hb with
      | far_comm hf => exact Quot.sound (PresRel.rel (VBRel.virt_far hf))
      | braid ha => exact Quot.sound (PresRel.rel (VBRel.virt_braid ha))
    | invol i => exact Quot.sound (PresRel.rel (VBRel.virt_invol i)))

private lemma diagRel {n : Nat} {u v : GenWord (Fin (n - 1) ⊕ Fin (n - 1))}
    (h : VBRel n u v) : evalWord (Sum.elim symmGen symmGen) u =
      evalWord (Sum.elim symmGen symmGen) v := by
  cases h with
  | real_far hf | virt_far hf => simpa [evalWord] using symmGen_far hf
  | real_braid ha | virt_braid ha => simpa [evalWord, mul_assoc] using symmGen_braid ha
  | virt_invol i => simpa [evalWord] using symmGen_invol i
  | mixed hm =>
    cases hm with
    | mixed_far hf => simpa [evalWord] using symmGen_far hf
    | mixed_braid ha => simpa [evalWord, mul_assoc] using symmGen_braid ha

private lemma forgetRel {n : Nat} {u v : GenWord (Fin (n - 1) ⊕ Fin (n - 1))}
    (h : VBRel n u v) : evalWord (Sum.elim (fun _ => 1) symmGen) u =
      evalWord (Sum.elim (fun _ => 1) symmGen) v := by
  cases h with
  | real_far _ | real_braid _ => simp [evalWord]
  | virt_far hf => simpa [evalWord] using symmGen_far hf
  | virt_braid ha => simpa [evalWord, mul_assoc] using symmGen_braid ha
  | virt_invol i => simpa [evalWord] using symmGen_invol i
  | mixed hm =>
    cases hm with
    | mixed_far _ => simp [evalWord]
    | @mixed_braid i j _ =>
      simp [evalWord, symmGen_invol i, symmGen_invol j]

private def phiDiag (n : Nat) : VirtualBraidGroup n →* SymmGroup n :=
  presLift (Sum.elim symmGen symmGen) (fun _ _ => diagRel)

private def phiForget (n : Nat) : VirtualBraidGroup n →* SymmGroup n :=
  presLift (Sum.elim (fun _ => 1) symmGen) (fun _ _ => forgetRel)

private def psiDiag (n : Nat) : ForbiddenVB n →* SymmGroup n :=
  presLift (Sum.elim symmGen symmGen) (fun _ _ h => by
    cases h with
    | of_vb hv => exact diagRel hv
    | forbidden hn =>
      have ha : adj
          (⟨0, by omega⟩ : Fin (n - 1)) ⟨1, by omega⟩ :=
        Or.inl rfl
      simpa [evalWord, mul_assoc] using symmGen_braid ha)

private def psiForget (n : Nat) : ForbiddenVB n →* SymmGroup n :=
  presLift (Sum.elim (fun _ => 1) symmGen) (fun _ _ h => by
    cases h with
    | of_vb hv => exact forgetRel hv
    | forbidden _ => simp [evalWord])

private def retractB {n : Nat} (hn : n ≤ 2) : VirtualBraidGroup n →* BraidGroup n :=
  presLift (Sum.elim braidGen (fun _ => 1)) (fun _ _ h => by
    have no_far : ∀ i j : Fin (n - 1), ¬ far i j := by
      rintro ⟨i, hi⟩ ⟨j, hj⟩ (h | h) <;> omega
    have no_adj : ∀ i j : Fin (n - 1), ¬ adj i j := by
      rintro ⟨i, hi⟩ ⟨j, hj⟩ (h | h) <;> omega
    cases h with
    | real_far hf | virt_far hf => exact False.elim (no_far _ _ hf)
    | real_braid ha | virt_braid ha => exact False.elim (no_adj _ _ ha)
    | virt_invol _ => simp [evalWord]
    | mixed hm =>
      cases hm with
      | mixed_far hf => exact False.elim (no_far _ _ hf)
      | mixed_braid ha => exact False.elim (no_adj _ _ ha))

private lemma sectionS (n : Nat) : Function.LeftInverse (phiForget n) (iotaS n) := by
  have h : (phiForget n).comp (iotaS n) = MonoidHom.id _ := by
    apply presentedGrp_hom_ext
    intro i
    change phiForget n (iotaS n (symmGen i)) = symmGen i
    rw [show iotaS n (symmGen i) = vbTau i from presLift_of _ _ i]
    exact presLift_of _ _ (Sum.inr i)
  intro x
  exact DFunLike.congr_fun h x

private lemma sectionB {n : Nat} (hn : n ≤ 2) :
    Function.LeftInverse (retractB hn) (iotaB n) := by
  have h : (retractB hn).comp (iotaB n) = MonoidHom.id _ := by
    apply presentedGrp_hom_ext
    intro i
    change retractB hn (iotaB n (braidGen i)) = braidGen i
    rw [show iotaB n (braidGen i) = vbSigma i from presLift_of _ _ i]
    exact presLift_of _ _ (Sum.inl i)
  intro x
  exact DFunLike.congr_fun h x

private lemma splitUnique {G H : Type*} [Group G] [Group H]
    (p : G →* H) (s : H →* G) (hs : Function.LeftInverse p s) (x : G) :
    ∃! q : G × H, p q.1 = 1 ∧ x = q.1 * s q.2 := by
  refine ⟨(x * (s (p x))⁻¹, p x), ⟨?_, ?_⟩, ?_⟩
  · simp [hs (p x)]
  · simp
  · rintro ⟨k, y⟩ ⟨hk, hxy⟩
    have hy : p x = y := by simpa [hk, hs y] using congrArg p hxy
    rw [hy, hxy]
    simp

private def cross {α : Type*} [DecidableEq α] (a b : α) (hab : a ≠ b)
    (t : ℤ) (ht : t = 0 ∨ t = 2) : Equiv.Perm (α → ℤ) where
  toFun v k := if k = a then t * v a + (1 - t) * v b else if k = b then v a else v k
  invFun v k := if k = a then v b else if k = b then (1 - t) * v a + t * v b else v k
  left_inv v := by
    funext k
    rcases eq_or_ne k a with rfl | ha
    · simp [hab.symm]
    · rcases eq_or_ne k b with rfl | hb
      · rcases ht with rfl | rfl <;> simp [hab.symm]
      · simp [ha, hb]
  right_inv v := by
    funext k
    rcases eq_or_ne k a with rfl | ha
    · rcases ht with rfl | rfl <;> simp [hab.symm]
    · rcases eq_or_ne k b with rfl | hb
      · simp [hab.symm]
      · simp [ha, hb]

private lemma cross_apply {α : Type*} [DecidableEq α] {a b : α} {hab : a ≠ b}
    {t : ℤ} {ht : t = 0 ∨ t = 2} (v : α → ℤ) (k : α) :
    cross a b hab t ht v k =
      (if k = a then t * v a + (1 - t) * v b else if k = b then v a else v k) := rfl

private lemma cross_far {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) {s t : ℤ}
    (hs : s = 0 ∨ s = 2) (ht : t = 0 ∨ t = 2) :
    cross a b hab s hs * cross c d hcd t ht = cross c d hcd t ht * cross a b hab s hs := by
  ext v k
  rcases eq_or_ne k a with rfl | ha
  swap
  rcases eq_or_ne k b with rfl | hb
  swap
  rcases eq_or_ne k c with rfl | hc
  swap
  rcases eq_or_ne k d with rfl | hd
  all_goals
    simp [Equiv.Perm.mul_apply, cross_apply, hab.symm, hcd.symm,
      hac.symm, had.symm, hbc.symm, hbd.symm, *]

private lemma cross_braid {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) {t : ℤ} (ht : t = 0 ∨ t = 2) :
    cross a b hab t ht * cross b c hbc t ht * cross a b hab t ht =
      cross b c hbc t ht * cross a b hab t ht * cross b c hbc t ht := by
  ext v k
  rcases eq_or_ne k a with rfl | ha
  swap
  rcases eq_or_ne k b with rfl | hb
  swap
  rcases eq_or_ne k c with rfl | hc
  all_goals
    simp [Equiv.Perm.mul_apply, cross_apply, hab.symm, hbc.symm, hac.symm, *] <;> ring

private lemma cross_mixed {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    cross a b hab 0 (Or.inl rfl) * cross b c hbc 2 (Or.inr rfl) *
        cross a b hab 0 (Or.inl rfl) =
      cross b c hbc 0 (Or.inl rfl) * cross a b hab 2 (Or.inr rfl) *
        cross b c hbc 0 (Or.inl rfl) := by
  ext v k
  rcases eq_or_ne k a with rfl | ha
  swap
  rcases eq_or_ne k b with rfl | hb
  swap
  rcases eq_or_ne k c with rfl | hc
  all_goals
    simp [Equiv.Perm.mul_apply, cross_apply, hab.symm, hbc.symm, hac.symm, *]

private lemma cross_invol {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    cross a b hab 0 (Or.inl rfl) * cross a b hab 0 (Or.inl rfl) = 1 := by
  ext v k
  rcases eq_or_ne k a with rfl | ha
  swap
  rcases eq_or_ne k b with rfl | hb
  all_goals simp [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, cross_apply, hab.symm, *]

private lemma cross_not_comm {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    cross a b hab 2 (Or.inr rfl) * cross a b hab 0 (Or.inl rfl) ≠
      cross a b hab 0 (Or.inl rfl) * cross a b hab 2 (Or.inr rfl) := by
  intro h
  have he := congrArg (fun p : Equiv.Perm (α → ℤ) => p (fun k => if k = a then 1 else 0) a) h
  norm_num [Equiv.Perm.mul_apply, cross_apply, hab.symm] at he
  omega

private lemma cross_forbidden {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    cross a b hab 2 (Or.inr rfl) * cross b c hbc 0 (Or.inl rfl) *
        cross a b hab 2 (Or.inr rfl) ≠
      cross b c hbc 0 (Or.inl rfl) * cross a b hab 2 (Or.inr rfl) *
        cross b c hbc 2 (Or.inr rfl) := by
  intro h
  have he := congrArg (fun p : Equiv.Perm (α → ℤ) => p (fun k => if k = a then 1 else 0) a) h
  norm_num [Equiv.Perm.mul_apply, cross_apply, hab, hab.symm, hbc, hbc.symm, hac, hac.symm] at he
  omega

private def idx0 {n : Nat} (i : Fin (n - 1)) : Fin n := ⟨i.val, by omega⟩
private def idx1 {n : Nat} (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, by omega⟩

private lemma endpoints_ne {n : Nat} (i : Fin (n - 1)) : idx0 i ≠ idx1 i := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = i.val + 1 at hv
  omega

private def indexedCross {n : Nat} (i : Fin (n - 1)) (t : ℤ) (ht : t = 0 ∨ t = 2) :
    Equiv.Perm (Fin n → ℤ) :=
  cross (idx0 i) (idx1 i) (endpoints_ne i) t ht

private lemma indexed_far {n : Nat} {i j : Fin (n - 1)} (h : far i j) {s t : ℤ}
    (hs : s = 0 ∨ s = 2) (ht : t = 0 ∨ t = 2) :
    indexedCross i s hs * indexedCross j t ht = indexedCross j t ht * indexedCross i s hs := by
  apply cross_far
  all_goals
    intro he
    have hv := congrArg Fin.val he
    simp only [idx0, idx1] at hv
    rcases h with h | h <;> omega

private lemma adjacent_endpoints {n : Nat} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    idx1 i = idx0 j ∧ idx0 i ≠ idx1 j :=
  ⟨Fin.ext h, by
    intro he
    have hv := congrArg Fin.val he
    change i.val = j.val + 1 at hv
    omega⟩

private lemma indexed_braid_step {n : Nat} {i j : Fin (n - 1)} (h : i.val + 1 = j.val)
    {t : ℤ} (ht : t = 0 ∨ t = 2) :
    indexedCross i t ht * indexedCross j t ht * indexedCross i t ht =
      indexedCross j t ht * indexedCross i t ht * indexedCross j t ht := by
  obtain ⟨he, hn⟩ := adjacent_endpoints h
  simpa only [indexedCross, he] using
    cross_braid (endpoints_ne i) (he ▸ endpoints_ne j : idx1 i ≠ idx1 j) hn ht

private lemma indexed_braid {n : Nat} {i j : Fin (n - 1)} (h : adj i j)
    {t : ℤ} (ht : t = 0 ∨ t = 2) :
    indexedCross i t ht * indexedCross j t ht * indexedCross i t ht =
      indexedCross j t ht * indexedCross i t ht * indexedCross j t ht := by
  rcases h with h | h
  · exact indexed_braid_step h ht
  · exact (indexed_braid_step h ht).symm

private lemma indexed_mixed_step {n : Nat} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    indexedCross i 0 (Or.inl rfl) * indexedCross j 2 (Or.inr rfl) * indexedCross i 0 (Or.inl rfl) =
      indexedCross j 0 (Or.inl rfl) * indexedCross i 2 (Or.inr rfl) * indexedCross j 0 (Or.inl rfl) := by
  obtain ⟨he, hn⟩ := adjacent_endpoints h
  simpa only [indexedCross, he] using
    cross_mixed (endpoints_ne i) (he ▸ endpoints_ne j : idx1 i ≠ idx1 j) hn

private lemma indexed_mixed {n : Nat} {i j : Fin (n - 1)} (h : adj i j) :
    indexedCross i 0 (Or.inl rfl) * indexedCross j 2 (Or.inr rfl) * indexedCross i 0 (Or.inl rfl) =
      indexedCross j 0 (Or.inl rfl) * indexedCross i 2 (Or.inr rfl) * indexedCross j 0 (Or.inl rfl) := by
  rcases h with h | h
  · exact indexed_mixed_step h
  · exact (indexed_mixed_step h).symm

private def crossGen {n : Nat} : Fin (n - 1) ⊕ Fin (n - 1) → Equiv.Perm (Fin n → ℤ)
  | .inl i => indexedCross i 2 (Or.inr rfl)
  | .inr i => indexedCross i 0 (Or.inl rfl)

private def vbRep (n : Nat) : VirtualBraidGroup n →* Equiv.Perm (Fin n → ℤ) :=
  presLift crossGen (fun _ _ h => by
    cases h with
    | real_far hf => simpa [evalWord, crossGen] using indexed_far hf (Or.inr rfl) (Or.inr rfl)
    | real_braid ha => simpa [evalWord, crossGen, mul_assoc] using indexed_braid ha (Or.inr rfl)
    | virt_far hf => simpa [evalWord, crossGen] using indexed_far hf (Or.inl rfl) (Or.inl rfl)
    | virt_braid ha => simpa [evalWord, crossGen, mul_assoc] using indexed_braid ha (Or.inl rfl)
    | virt_invol i => simpa [evalWord, crossGen, indexedCross] using cross_invol (endpoints_ne i)
    | mixed hm =>
      cases hm with
      | mixed_far hf => simpa [evalWord, crossGen] using indexed_far hf (Or.inr rfl) (Or.inl rfl)
      | mixed_braid ha => simpa [evalWord, crossGen, mul_assoc] using indexed_mixed ha)

private lemma repSigma {n : Nat} (i : Fin (n - 1)) :
    vbRep n (vbSigma i) = indexedCross i 2 (Or.inr rfl) := presLift_of _ _ (Sum.inl i)

private lemma repTau {n : Nat} (i : Fin (n - 1)) :
    vbRep n (vbTau i) = indexedCross i 0 (Or.inl rfl) := presLift_of _ _ (Sum.inr i)

private lemma vb_not_comm {n : Nat} (i : Fin (n - 1)) :
    vbSigma i * vbTau i ≠ vbTau i * vbSigma i := by
  intro h
  exact cross_not_comm (endpoints_ne i) (by
    simpa only [map_mul, repSigma, repTau, indexedCross] using congrArg (vbRep n) h)

private lemma vb_forbidden {n : Nat} {i j : Fin (n - 1)} (hij : i.val + 1 = j.val) :
    vbSigma i * vbTau j * vbSigma i ≠ vbTau j * vbSigma i * vbSigma j := by
  intro h
  obtain ⟨he, hn⟩ := adjacent_endpoints hij
  exact cross_forbidden (endpoints_ne i) (he ▸ endpoints_ne j : idx1 i ≠ idx1 j) hn (by
    simpa only [map_mul, repSigma, repTau, indexedCross, he] using congrArg (vbRep n) h)

end OMA.S_mo_348223.Sol

open OMA.S_mo_348223 OMA.S_mo_348223.Sol in
theorem OMA.solution : type_of% @OMA.S_mo_348223.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ π
    refine ⟨Monoid.Coprod G H, inferInstance, Monoid.Coprod.inl, Monoid.Coprod.inr,
      Monoid.Coprod.lift π (MonoidHom.id H), Monoid.Coprod.lift 1 (MonoidHom.id H),
      Monoid.Coprod.inl_injective, Monoid.Coprod.inr_injective,
      fun g => by simp, fun h => by simp, fun g => by simp, fun h => by simp, ?_⟩
    intro W _ fG fH
    refine ⟨Monoid.Coprod.lift fG fH, ⟨fun g => by simp, fun h => by simp⟩, ?_⟩
    intro Φ ⟨hG, hH⟩
    apply Monoid.Coprod.hom_ext
    · ext g
      simpa using hG g
    · ext h
      simpa using hH h
  · intro n
    refine ⟨iotaB n, iotaS n, phiDiag n, phiForget n,
      fun i => presLift_of _ _ i, fun i => presLift_of _ _ i,
      fun i => presLift_of _ _ (Sum.inl i), fun i => presLift_of _ _ (Sum.inr i),
      fun i => presLift_of _ _ (Sum.inl i), fun i => presLift_of _ _ (Sum.inr i),
      (sectionS n).injective, fun hn => (sectionB hn).injective,
      splitUnique (phiForget n) (iotaS n) (sectionS n), ?_, ?_, vb_not_comm⟩
    · intro u v h
      cases h <;> rfl
    · intro u v h
      cases h <;> rfl
  · intro n hn
    refine ⟨⟨psiDiag n, psiForget n,
      fun i => presLift_of _ _ (Sum.inl i), fun i => presLift_of _ _ (Sum.inr i),
      fun i => presLift_of _ _ (Sum.inl i), fun i => presLift_of _ _ (Sum.inr i)⟩, ?_⟩
    exact vb_forbidden rfl
