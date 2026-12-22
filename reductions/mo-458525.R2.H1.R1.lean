import OMAReductions.R_mo_458525_R2

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_458525
open scoped BigOperators

namespace OMA.R_mo_458525_R2_H1_R1

/-- Rooted dissections with every spoke present. -/
def H1 : Prop :=
  ∀ n m : ℕ, 1 ≤ m → m ≤ n →
    ∃ f : Fin (max 1 ((n-1).choose (m-1) * (n+m).choose (m-1) / m)) ↪
        SimpleGraph (Fin (n+3)),
    ∀ i, let G := f i
      G.edgeSet.ncard = 2*n+3+m ∧
      (∀ a b, 0 < a.val → b.val = a.val+1 → G.Adj a b) ∧
      G.Adj 1 (Fin.last (n+2)) ∧
      (∀ a b c d, 0 < a.val → a < b → b < c → c < d → G.Adj a c → ¬ G.Adj b d) ∧
      (∀ a, a ≠ 0 → G.Adj 0 a)

/-- Rooted dissections with at least one spoke omitted. The stricter count
only uses dissections for which the apex is the unique largest-degree vertex. -/
def H2 : Prop :=
  let F := fun n r : ℕ =>
    (∑ b ∈ Finset.Icc 1 (min r (n+1-r)), r.choose b * (n-r).choose (b-1) *
      (∑ i ∈ Finset.range (r-b+1), (r-b).choose i * (n-1+2*b+i).choose (b-1))) / r
  ∀ n m : ℕ, 1 ≤ m → m ≤ n → ∀ t : Bool,
    ∃ f : Fin (∑ r ∈ (Finset.Icc (m+1) n).filter (fun r => t = false ∨ 2*r < n+m),
          F n r * r.choose m) ↪ SimpleGraph (Fin (n+3)),
    ∀ i, let G := f i
      G.edgeSet.ncard = 2*n+3+m ∧
      (∀ a b, 0 < a.val → b.val = a.val+1 → G.Adj a b) ∧
      G.Adj 1 (Fin.last (n+2)) ∧
      (∀ a b c d, 0 < a.val → a < b → b < c → c < d → G.Adj a c → ¬ G.Adj b d) ∧
      (G.neighborSet 0).ncard ≥ 3 ∧
      (∃ a, a ≠ 0 ∧ ¬ G.Adj 0 a) ∧
      (∀ a : Fin (n+3), a ≠ 0 → ¬ G.Adj 0 a →
        ∃ b : Fin (n+3), b ≠ 0 ∧ G.Adj a b ∧
          (a.val+1 < b.val ∨ b.val+1 < a.val) ∧
          ¬ ((a = 1 ∧ b = Fin.last (n+2)) ∨ (b = 1 ∧ a = Fin.last (n+2)))) ∧
      (t = true → ∀ a, a ≠ 0 → (G.neighborSet a).ncard < (G.neighborSet 0).ncard)

/-- The geometric and connectivity criterion for a rim with chords and spokes. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ G : SimpleGraph (Fin (n+3)),
    (∀ a b, 0 < a.val → b.val = a.val+1 → G.Adj a b) →
    G.Adj 1 (Fin.last (n+2)) →
    (∀ a b c d, 0 < a.val → a < b → b < c → c < d → G.Adj a c → ¬ G.Adj b d) →
    (G.neighborSet 0).ncard ≥ 3 →
    (∀ a : Fin (n+3), a ≠ 0 → ¬ G.Adj 0 a →
      ∃ b : Fin (n+3), b ≠ 0 ∧ G.Adj a b ∧
        (a.val+1 < b.val ∨ b.val+1 < a.val) ∧
        ¬ ((a = 1 ∧ b = Fin.last (n+2)) ∨ (b = 1 ∧ a = Fin.last (n+2)))) →
    ThreeConnected G ∧ HasPlaneDrawing G

/-- Once the apex is marked the rim has only dihedral relabellings. A unique
maximum-degree apex or a universal apex does not require a mark. -/
def H4 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (t : Bool) (A : Type) (f : A ↪ SimpleGraph (Fin (n+3))),
    (∀ i, let G := f i
      (∀ a b, 0 < a.val → b.val = a.val+1 → G.Adj a b) ∧
      G.Adj 1 (Fin.last (n+2)) ∧
      (∀ a b c d, 0 < a.val → a < b → b < c → c < d → G.Adj a c → ¬ G.Adj b d) ∧
      (t = true → (∀ a, a ≠ 0 → G.Adj 0 a) ∨
        (∀ a, a ≠ 0 → (G.neighborSet a).ncard < (G.neighborSet 0).ncard))) →
    ∀ i, Nonempty ({j : A // Nonempty (f j ≃g f i)} ↪
      Fin (2*(n+2)*(if t then 1 else n+3)))

theorem unroot {A : Type} [Fintype A] {N d k : ℕ} {P : ℕ → Prop}
    (hd : 0 < d) (hk : k * d ≤ Fintype.card A)
    (g : A → SimpleGraph (Fin N))
    (good : ∀ a, ThreeConnected (g a) ∧ HasPlaneDrawing (g a) ∧ P (g a).edgeSet.ncard)
    (bound : ∀ a : A, Nonempty ({b : A // Nonempty (g b ≃g g a)} ↪ Fin d)) :
    HasGraphInjection (Fin k) N P := by
  classical
  let s : Setoid A := ⟨fun a b => Nonempty (g a ≃g g b),
    fun _ => ⟨SimpleGraph.Iso.refl⟩,
    fun ⟨i⟩ => ⟨i.symm⟩, fun ⟨i⟩ ⟨j⟩ => ⟨i.trans j⟩⟩
  let q := Quotient.mk s
  let : Fintype (Quotient s) := Fintype.ofFinite _
  have related (a : A) : Nonempty (g a ≃g g (q a).out) :=
    Quotient.exact (s := s) (Quotient.out_eq (q a)).symm
  let code (y : Quotient s) := Classical.choice (bound y.out)
  let pair (a : A) : Quotient s × Fin d := (q a,code (q a) ⟨a,related a⟩)
  have inj : Function.Injective pair := by
    intro a b eq
    have h : q a = q b := congrArg Prod.fst eq
    have e : code (q a) ⟨a,related a⟩ = code (q b) ⟨b,related b⟩ := congrArg Prod.snd eq
    have aux (y z : Quotient s) (r : y = z)
        (u : {b : A // Nonempty (g b ≃g g y.out)})
        (v : {b : A // Nonempty (g b ≃g g z.out)})
        (t : code y u = code z v) : u.val = v.val := by
      subst z
      exact congrArg Subtype.val ((code y).injective t)
    exact aux _ _ h ⟨a,related a⟩ ⟨b,related b⟩ e
  have le : k ≤ Fintype.card (Quotient s) := by
    have c := hk.trans (Fintype.card_le_of_injective pair inj)
    rw [Fintype.card_prod,Fintype.card_fin] at c
    exact Nat.le_of_mul_le_mul_right c hd
  let f (i : Fin k) := (Fintype.equivFin (Quotient s)).symm (Fin.castLE le i)
  have fi : Function.Injective f := by
    intro a b h
    have e := (Fintype.equivFin (Quotient s)).symm.injective h
    exact Fin.ext (congrArg (fun i : Fin (Fintype.card (Quotient s)) => i.val) e)
  refine ⟨fun i => g (f i).out, fun i => good _, ?_⟩
  intro a b h
  exact fi ((f a).out_eq.symm.trans ((Quotient.sound (s := s) h).trans (f b).out_eq))

private theorem combine {a b n : ℕ} {P : ℕ → Prop}
    (ha : HasGraphInjection (Fin a) n P) (hb : HasGraphInjection (Fin b) n P) :
    HasGraphInjection (Fin (max a b)) n P := by
  rcases le_total a b with h | h
  · simpa [max_eq_right h] using hb
  · simpa [max_eq_left h] using ha

private theorem universalDegree {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin (n+3)))
    (h : ∀ a, a ≠ 0 → G.Adj 0 a) : 3 ≤ (G.neighborSet 0).ncard := by
  have e : G.neighborSet 0 = ({0} : Set (Fin (n+3)))ᶜ := by
    ext a
    change G.Adj 0 a ↔ a ≠ 0
    exact ⟨fun e => e.ne.symm, h a⟩
  rw [e, Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

private theorem sumEmbed {A B C : Type} (f : A ↪ C) (g : B ↪ C)
    (h : ∀ a b, f a ≠ g b) : Function.Injective (Sum.elim f g) := by
  intro a b e
  rcases a with a | a <;> rcases b with b | b
  · exact congrArg Sum.inl (f.injective e)
  · exact False.elim (h a b e)
  · exact False.elim (h b a e.symm)
  · exact congrArg Sum.inr (g.injective e)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_458525_R2.H1 := by
  classical
  intro h1 h2 h3 h4
  unfold OMA.R_mo_458525_R2.H1
  dsimp only
  intro n m hm hmn
  have hn : 1 ≤ n := hm.trans hmn
  obtain ⟨f, hf⟩ := h1 n m hm hmn
  obtain ⟨g, hg⟩ := h2 n m hm hmn true
  obtain ⟨j, hj⟩ := h2 n m hm hmn false
  have full (i : _) : ThreeConnected (f i) ∧ HasPlaneDrawing (f i) ∧
      (f i).edgeSet.ncard = 2*n+3+m := by
    obtain ⟨ec, side, base, nc, spoke⟩ := hf i
    obtain ⟨conn, draw⟩ := h3 n hn (f i) side base nc
      (universalDegree hn _ spoke) (fun a ha hna => False.elim (hna (spoke a ha)))
    exact ⟨conn, draw, ec⟩
  apply combine
  · let i₀ : Fin (max 1 ((n-1).choose (m-1) * (n+m).choose (m-1) / m)) :=
      ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩
    exact ⟨fun _ => f i₀, fun _ => full i₀, fun _ _ _ => Subsingleton.elim _ _⟩
  apply combine
  · let u : _ ↪ SimpleGraph (Fin (n+3)) := ⟨Sum.elim f g, sumEmbed f g (by
      intro a b e
      obtain ⟨x, hx, hnx⟩ := (hg b).2.2.2.2.2.1
      exact hnx (e ▸ (hf a).2.2.2.2 x hx))⟩
    have hu1 a : u (.inl a) = f a := rfl
    have hu2 b : u (.inr b) = g b := rfl
    refine unroot (d := 2*(n+2)) (by omega) ?_ u ?_ ?_
    · simp only [Fintype.card_sum, Fintype.card_fin, Bool.true_eq_false, false_or]
      refine (Nat.div_mul_le_self _ _).trans ?_
      exact Nat.add_le_add_right (le_max_right _ _) _
    · intro i
      cases i with
      | inl a => rw [hu1]; exact full a
      | inr b =>
        rw [hu2]
        obtain ⟨ec, side, base, nc, deg, _, inc, _⟩ := hg b
        obtain ⟨conn, draw⟩ := h3 n hn _ side base nc deg inc
        exact ⟨conn, draw, ec⟩
    · simpa using h4 n hn true _ u (by
        intro i
        cases i with
        | inl a =>
          obtain ⟨_, side, base, nc, spoke⟩ := hf a
          exact ⟨side, base, nc, fun _ => Or.inl spoke⟩
        | inr b =>
          obtain ⟨_, side, base, nc, _, _, _, top⟩ := hg b
          exact ⟨side, base, nc, fun h => Or.inr (top h)⟩)
  · refine unroot (d := 2*(n+2)*(n+3)) (by positivity) ?_ j ?_ ?_
    · simpa using Nat.div_mul_le_self _ (2*(n+2)*(n+3))
    · intro a
      obtain ⟨ec, side, base, nc, deg, _, inc, _⟩ := hj a
      obtain ⟨conn, draw⟩ := h3 n hn _ side base nc deg inc
      exact ⟨conn, draw, ec⟩
    · simpa using h4 n hn false _ j (by
        intro a
        obtain ⟨_, side, base, nc, _, _, _, _⟩ := hj a
        exact ⟨side, base, nc, fun h => Bool.noConfusion h⟩)

end OMA.R_mo_458525_R2_H1_R1
