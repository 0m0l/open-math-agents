import OMAStatements.S_mo_402105
import Mathlib

open Matrix

namespace P402105

def G : SimpleGraph (Fin 4) where
  Adj a b := (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance decG : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable ((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)))

def Mc (i : Fin 4) : Matrix (Fin 4) (Fin 4) ℚ :=
  fun a b => if G.Adj a b ∧ a ≠ i ∧ b ≠ i then 1 else 0

lemma card_eq (i : Fin 4) : OMA.S_mo_402105.cardMatrix G i = Mc i := by
  ext a b
  unfold OMA.S_mo_402105.cardMatrix Mc
  congr

def Mpsi (S : Fin 4 → Equiv.Perm (Fin 4)) : Matrix (Fin 4) (Fin 4) ℚ :=
  (1 / (((4 : ℕ) : ℚ) - 2)) • ∑ i : Fin 4, (S i).permMatrix ℚ * Mc i * ((S i).permMatrix ℚ)ᵀ

lemma psi_eq (S : Fin 4 → Equiv.Perm (Fin 4)) : OMA.S_mo_402105.Psi G S = Mpsi S := by
  unfold OMA.S_mo_402105.Psi Mpsi
  simp only [card_eq]

def S1 : Fin 4 → Equiv.Perm (Fin 4) := fun _ => 1
def S2 : Fin 4 → Equiv.Perm (Fin 4) :=
  ![Equiv.swap 0 2, Equiv.swap 1 3, Equiv.swap 2 3, Equiv.swap 0 1]

lemma coh1 : OMA.S_mo_402105.Coherent G S1 := by
  unfold OMA.S_mo_402105.Coherent; rw [psi_eq]; decide +kernel

lemma coh2 : OMA.S_mo_402105.Coherent G S2 := by
  unfold OMA.S_mo_402105.Coherent; rw [psi_eq]; decide +kernel

lemma noconj : ¬ ∃ Q : Equiv.Perm (Fin 4),
    Mpsi S1 = Q.permMatrix ℚ * Mpsi S2 * (Q.permMatrix ℚ)ᵀ := by
  decide +kernel

/-- symmetric index of the 6 vertex pairs -/
def idx (a b : Fin 4) : Fin 6 :=
  ![![0, 0, 1, 2], ![0, 0, 3, 4], ![1, 3, 0, 5], ![2, 4, 5, 0]] a b

def rep : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def mk (e : Fin 6 → Bool) (a b : Fin 4) : Bool := if a = b then false else e (idx a b)

def OneOff (h : Fin 4 → Fin 4 → Bool) (v : Fin 4) : Prop :=
  ∃ a b, a ≠ v ∧ b ≠ v ∧ h a b = true ∧
    ∀ c d, c ≠ v → d ≠ v → h c d = true → (c = a ∧ d = b) ∨ (c = b ∧ d = a)

instance (h : Fin 4 → Fin 4 → Bool) (v : Fin 4) : Decidable (OneOff h v) := by
  unfold OneOff; infer_instance

def M1 : Fin 4 → Fin 4 → Bool := mk ![false, false, true, true, false, false]
def M2 : Fin 4 → Fin 4 → Bool := mk ![false, true, false, false, true, false]
def M3 : Fin 4 → Fin 4 → Bool := mk ![true, false, false, false, false, true]

lemma classify : ∀ e : Fin 6 → Bool, (∀ v, OneOff (mk e) v) →
    mk e = M1 ∨ mk e = M2 ∨ mk e = M3 := by
  decide +kernel

lemma iso1 : ∀ x y, G.Adj x y ↔ M1 (Equiv.refl (Fin 4) x) (Equiv.refl (Fin 4) y) = true := by
  decide
lemma iso2 : ∀ x y, G.Adj x y ↔ M2 ((Equiv.swap 2 3) x) ((Equiv.swap 2 3) y) = true := by
  decide
lemma iso3 : ∀ x y, G.Adj x y ↔ M3 ((Equiv.swap 1 3) x) ((Equiv.swap 1 3) y) = true := by
  decide

/-- the edge of each card of `G` -/
def ce : Fin 4 → Fin 4 × Fin 4 := ![(1, 2), (0, 3), (0, 3), (1, 2)]

lemma ce_spec : ∀ i, (ce i).1 ≠ i ∧ (ce i).2 ≠ i ∧ G.Adj (ce i).1 (ce i).2 := by decide

lemma ce_uniq : ∀ i x y, x ≠ i → y ≠ i → G.Adj x y →
    (x = (ce i).1 ∧ y = (ce i).2) ∨ (x = (ce i).2 ∧ y = (ce i).1) := by decide

lemma lhs : OMA.S_mo_402105.AllReconstructionsIso G := by
  classical
  intro H ⟨σ, hσ⟩
  let h : Fin 4 → Fin 4 → Bool := fun a b => decide (H.Adj a b)
  have hoff : ∀ v, OneOff h v := by
    intro v
    obtain ⟨φ⟩ := hσ (σ.symm v)
    have hv : σ (σ.symm v) = v := σ.apply_symm_apply v
    set i := σ.symm v with hi
    obtain ⟨s1, s2, sadj⟩ := ce_spec i
    let x : ({i}ᶜ : Set (Fin 4)) := ⟨(ce i).1, by simpa using s1⟩
    let y : ({i}ᶜ : Set (Fin 4)) := ⟨(ce i).2, by simpa using s2⟩
    have hx := (φ x).2
    have hy := (φ y).2
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, hv] at hx hy
    refine ⟨(φ x).1, (φ y).1, hx, hy, ?_, ?_⟩
    · have : (H.induce ({σ i}ᶜ : Set (Fin 4))).Adj (φ x) (φ y) := φ.map_adj_iff.2 sadj
      simpa [h] using this
    · intro c d hc hd hcd
      have hc' : c ∈ ({σ i}ᶜ : Set (Fin 4)) := by simpa [hv] using hc
      have hd' : d ∈ ({σ i}ᶜ : Set (Fin 4)) := by simpa [hv] using hd
      have hadj : (H.induce ({σ i}ᶜ : Set (Fin 4))).Adj ⟨c, hc'⟩ ⟨d, hd'⟩ := by
        simpa [h] using hcd
      have hg := φ.symm.map_adj_iff.2 hadj
      have hx1 := (φ.symm ⟨c, hc'⟩).2
      have hy1 := (φ.symm ⟨d, hd'⟩).2
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx1 hy1
      have hu := ce_uniq i _ _ hx1 hy1 hg
      have ec : φ (φ.symm ⟨c, hc'⟩) = ⟨c, hc'⟩ := φ.apply_symm_apply _
      have ed : φ (φ.symm ⟨d, hd'⟩) = ⟨d, hd'⟩ := φ.apply_symm_apply _
      rcases hu with ⟨u1, u2⟩ | ⟨u1, u2⟩
      · left
        have e1 : φ.symm ⟨c, hc'⟩ = x := Subtype.ext u1
        have e2 : φ.symm ⟨d, hd'⟩ = y := Subtype.ext u2
        rw [e1] at ec; rw [e2] at ed
        exact ⟨by rw [ec], by rw [ed]⟩
      · right
        have e1 : φ.symm ⟨c, hc'⟩ = y := Subtype.ext u1
        have e2 : φ.symm ⟨d, hd'⟩ = x := Subtype.ext u2
        rw [e1] at ec; rw [e2] at ed
        exact ⟨by rw [ec], by rw [ed]⟩
  have hsymm : ∀ a b, h a b = h b a := by
    intro a b; simp only [h]; exact decide_eq_decide.2 (H.adj_comm a b)
  have hirr : ∀ a, h a a = false := by intro a; simp [h]
  have hmk : h = mk (fun k => h (rep k).1 (rep k).2) := by
    funext a b
    fin_cases a <;> fin_cases b <;>
      first
      | exact hirr _
      | rfl
      | exact hsymm _ _
  have hc := classify (fun k => h (rep k).1 (rep k).2) (by rw [← hmk]; exact hoff)
  rw [← hmk] at hc
  have mkiso : ∀ p : Equiv.Perm (Fin 4), (∀ x y, G.Adj x y ↔ h (p x) (p y) = true) →
      Nonempty (G ≃g H) := by
    intro p hp
    refine ⟨{ toEquiv := p, map_rel_iff' := ?_ }⟩
    intro x y
    have := hp x y
    simp only [h, decide_eq_true_eq] at this
    exact this.symm
  rcases hc with hc | hc | hc
  · exact mkiso (Equiv.refl _) (by rw [hc]; exact iso1)
  · exact mkiso (Equiv.swap 2 3) (by rw [hc]; exact iso2)
  · exact mkiso (Equiv.swap 1 3) (by rw [hc]; exact iso3)

end P402105

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402105.main) := by
  intro hmain
  have h := (hmain 4 (by norm_num) P402105.G).1 P402105.lhs
  obtain ⟨Q, hQ⟩ := h P402105.S1 P402105.S2 P402105.coh1 P402105.coh2
  rw [P402105.psi_eq, P402105.psi_eq] at hQ
  exact P402105.noconj ⟨Q, hQ⟩
