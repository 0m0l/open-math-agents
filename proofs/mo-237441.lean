import OMAStatements.S_mo_237441
import Mathlib

private def Good {A : Type} [LT A] (b : Bool) (f : Fin 4 → A) : Prop :=
  if b then f 0 < f 1 ∧ f 2 < f 3 ∧ f 0 < f 2 else f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3
private abbrev Pat (b : Bool) (n : ℕ) := {f : Fin 4 → Fin n // Good b f ∧ Function.Surjective f}
private def w (k n a : ℕ) := if k = n then a else 0
private def wt (b : Bool) (k : ℕ) := if b then w k 3 2 + w k 4 3 else w k 2 2 + w k 3 12 + w k 4 24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma pc (b : Bool) (n : ℕ) : Nat.card (Pat b n) = wt b n := by
  by_cases hn : n ≤ 4
  · interval_cases n <;> cases b <;> unfold Pat Good Function.Surjective <;> simp only [if_true, if_false, Bool.false_eq_true] <;> rw [Nat.card_eq_fintype_card] <;> decide
  · have he : IsEmpty (Pat b n) := ⟨fun f => by have h := Fintype.card_le_of_surjective _ f.2.2; simp at h; omega⟩
    rw [Nat.card_eq_zero.mpr (Or.inl he)]; cases b <;> simp [wt,w, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega]

private lemma fiber {A : Type} [LinearOrder A] [Fintype A] (s : Finset A) (b : Bool) :
    Nat.card {x : {f : Fin 4 → A // Good b f} // Finset.univ.image x.val = s} = wt b s.card := by
  classical
  let e := s.orderIsoOfFin rfl
  let g (p : Pat b s.card) (i : Fin 4) : A := (e (p.val i)).val
  have hg (p : Pat b s.card) : Good b (g p) := by
    have h := p.2.1
    cases b <;> simpa [Good,g, Subtype.coe_lt_coe, Subtype.coe_inj] using h
  have hi (p : Pat b s.card) : Finset.univ.image (g p) = s := by
    ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and]; constructor
    · rintro ⟨i,rfl⟩; exact (e _).property
    · intro ha; obtain ⟨i,hi⟩ := p.2.2 (e.symm ⟨a,ha⟩); exact ⟨i,by simp [g,hi]⟩
  let F (p : Pat b s.card) : {x : {f : Fin 4 → A // Good b f} // Finset.univ.image x.val = s} := ⟨⟨g p,hg p⟩,hi p⟩
  rw [← pc]; symm; apply Nat.card_congr (Equiv.ofBijective F _)
  constructor
  · intro p q h; apply Subtype.ext; funext i; apply e.injective; apply Subtype.ext; exact congrArg (fun z => z.val.val i) h
  · rintro ⟨⟨f,hf⟩,hs⟩
    have hm (i) : f i ∈ s := by rw [← hs]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    let p i := e.symm ⟨f i,hm i⟩
    have hp : Good b p := by cases b <;> simpa [Good,p] using hf
    have hsur : Function.Surjective p := by
      intro j; have hj : (e j).val ∈ Finset.univ.image f := (congrArg (fun t => (e j).val ∈ t) hs).mpr (e j).property
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hj
      refine ⟨i,e.symm_apply_eq.mpr (Subtype.ext hi)⟩
    exact ⟨⟨p,hp,hsur⟩,by apply Subtype.ext; apply Subtype.ext; funext i; simp [F,g,p]⟩

private lemma count {A : Type} [LinearOrder A] [Fintype A] (b : Bool) : Nat.card {f : Fin 4 → A // Good b f} = ∑ s : Finset A, wt b s.card := by
  classical
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (fun x : {f : Fin 4 → A // Good b f} => Finset.univ.image x.val)), Nat.card_eq_fintype_card, Fintype.card_sigma]; apply Finset.sum_congr rfl; intro s _; rw [← Nat.card_eq_fintype_card, fiber]

private lemma sw (A : Type) [Fintype A] (n a : ℕ) : (∑ s : Finset A, w s.card n a) = a * (Fintype.card A).choose n := by
  classical
  unfold w
  rw [← Finset.sum_filter]
  have h : Finset.univ.filter (fun s : Finset A => s.card = n) = Finset.univ.powersetCard n := by ext; simp [Finset.mem_powersetCard]
  simp [h,Nat.mul_comm]

open OMA.S_mo_237441
private lemma sc (m d : ℕ) : Fintype.card (Support m d) = m.choose (d+2) := by
  classical
  rw [Fintype.card_of_subtype (Finset.univ.powersetCard (d+2)) (by intro x; simp [Finset.mem_powersetCard])]; simp
private lemma lc {m d : ℕ} (s : Support m d) : Fintype.card (LocalCircuit d s.val) = d+2 := by
  classical
  rw [Fintype.card_of_subtype (s.val.powersetCard (d+1)) (fun _ => Finset.mem_powersetCard), Finset.card_powersetCard, s.property, ← Nat.choose_symm (show d+1 ≤ d+2 by omega), show d+2-(d+1) = 1 by omega, Nat.choose_one_right]

theorem OMA.solution : type_of% @OMA.S_mo_237441.main := by
  classical
  intro m d hd key hk
  letI (s : Support m d) : LinearOrder (LocalCircuit d s.val) := LinearOrder.lift' (fun x => key x.val) (hk.comp Subtype.val_injective)
  constructor
  · rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    change (∑ s : Support m d, Fintype.card {f : Fin 4 → LocalCircuit d s.val // f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3}) = _
    calc
      (∑ s : Support m d, Fintype.card {f : Fin 4 → LocalCircuit d s.val // f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3}) = ∑ s : Support m d, (2*(d+2).choose 2 + 12*(d+2).choose 3 + 24*(d+2).choose 4) := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [← Nat.card_eq_fintype_card]
        have h := count (A := LocalCircuit d s.val) false
        simpa [Good, wt, Finset.sum_add_distrib, sw, lc] using h
      _ = _ := by simp [sc]
  · rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    change (∑ s : Support m d, Fintype.card {f : Fin 4 → LocalCircuit d s.val // key (f 0).val < key (f 1).val ∧ key (f 2).val < key (f 3).val ∧ key (f 0).val < key (f 2).val}) = _
    calc
      (∑ s : Support m d, Fintype.card {f : Fin 4 → LocalCircuit d s.val // key (f 0).val < key (f 1).val ∧ key (f 2).val < key (f 3).val ∧ key (f 0).val < key (f 2).val}) = ∑ s : Support m d, (2*(d+2).choose 3 + 3*(d+2).choose 4) := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [← Nat.card_eq_fintype_card]
        letI : LinearOrder (LocalCircuit d s.val) := LinearOrder.lift' (fun x => key x.val) (hk.comp Subtype.val_injective)
        have h := count (A := LocalCircuit d s.val) true
        simp only [Good, wt, if_true, Finset.sum_add_distrib, sw, lc] at h
        exact h
      _ = _ := by simp [sc]
