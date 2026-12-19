import OMAReductions.R_wp_szymanski_s_conjecture_R1
import Mathlib

/-!
# Routing through two parallel layers

At a chosen coordinate, color each demand by the layer where it is to
travel. In either color no two sources may have the same projection,
and the same goes for destinations. At a given projection, require that
either all sources or all destinations already lie in their assigned layer.

A route then has at most one initial switch, a walk within one layer,
and at most one final switch. The last condition prevents a switch at the
input of one route from reusing the final switch of another. The two
layer permutations need no relation to each other.
-/

namespace OMA.R_wp_szymanski_s_conjecture_R1_H2_R3

open OMA.S_wp_szymanski_s_conjecture
open SimpleGraph

/-- The two projected matchings give permutations of the smaller cube. -/
def H1 : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin (n+1) → Bool)) (i : Fin (n+1))
    (c : (Fin (n+1) → Bool) → Bool),
    let drop := fun (v : Fin (n+1) → Bool) (j : Fin n) => v (i.succAbove j)
    Function.Injective (fun v => (c v, drop v)) →
    Function.Injective (fun v => (c v, drop (σ v))) →
    ∃ τ : Bool → Equiv.Perm (Fin n → Bool), ∀ v, τ (c v) (drop v) = drop (σ v)

/-- Small cubes with no admissible coordinate coloring. -/
def H2 : Prop :=
  ∀ n : ℕ, n < 4 → ∀ σ : Equiv.Perm (Fin (n+1) → Bool),
    (¬ ∃ (i : Fin (n+1)) (c : (Fin (n+1) → Bool) → Bool),
      let drop := fun (v : Fin (n+1) → Bool) (j : Fin n) => v (i.succAbove j)
      Function.Injective (fun v => (c v, drop v)) ∧
      Function.Injective (fun v => (c v, drop (σ v))) ∧
      ∀ u v, drop u = drop (σ v) → u i = c u ∨ σ v i = c v) →
    IsRoutable (n+1) σ

/-- Larger cubes with no admissible coordinate coloring. -/
def H3 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ σ : Equiv.Perm (Fin (n+1) → Bool),
    (¬ ∃ (i : Fin (n+1)) (c : (Fin (n+1) → Bool) → Bool),
      let drop := fun (v : Fin (n+1) → Bool) (j : Fin n) => v (i.succAbove j)
      Function.Injective (fun v => (c v, drop v)) ∧
      Function.Injective (fun v => (c v, drop (σ v))) ∧
      ∀ u v, drop u = drop (σ v) → u i = c u ∨ σ v i = c v) →
    IsRoutable (n+1) σ

theorem unique_bit {n : ℕ} {v w : Fin n → Bool} :
    (hypercube n).Adj v w ↔ ∃ i, ∀ j, (v j ≠ w j ↔ j = i) := by
  change hammingDist v w = 1 ↔ _
  rw [hammingDist, Finset.card_eq_one]
  simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]

/-- Change the chosen bit, using no dart if it already agrees. -/
theorem switch {n : ℕ} (i : Fin (n+1)) (v w : Fin (n+1) → Bool)
    (h : ∀ j, v (i.succAbove j) = w (i.succAbove j)) :
    ∃ p : (hypercube (n+1)).Walk v w,
      ∀ d ∈ p.darts, d.fst = v ∧ d.snd = w ∧ d.fst i ≠ d.snd i := by
  by_cases he : v i = w i
  · have hv : v = w := by
      funext j
      by_cases hj : j = i
      · exact hj ▸ he
      obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hj
      exact h a
    subst w
    exact ⟨.nil, by simp⟩
  · have ha : (hypercube (n+1)).Adj v w := by
      refine unique_bit.mpr ⟨i, ?_⟩
      intro j
      by_cases hj : j = i
      · subst j
        simp [he]
      obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hj
      simp [h a, Fin.succAbove_ne]
    refine ⟨ha.toWalk, ?_⟩
    intro d hd
    rw [Adj.darts_toWalk, List.mem_singleton] at hd
    subst d
    exact ⟨rfl,rfl,he⟩

/-- Each half of a coordinate cut contains a copy of the smaller graph. -/
theorem layer {n : ℕ} (i : Fin (n+1)) (b : Bool) :
    ∃ L : hypercube n →g hypercube (n+1), Function.Injective L ∧
      (∀ x, L x i = b) ∧ ∀ x j, L x (i.succAbove j) = x j := by
  let f : (Fin n → Bool) → (Fin (n+1) → Bool) :=
    fun x => Fin.insertNth (α := fun _ => Bool) i b x
  have hf : ∀ x, f x i = b := fun x => Fin.insertNth_apply_same (α := fun _ => Bool) i b x
  have hg : ∀ x j, f x (i.succAbove j) = x j :=
    fun x j => Fin.insertNth_apply_succAbove (α := fun _ => Bool) i b x j
  have hadj : ∀ {x y}, (hypercube n).Adj x y → (hypercube (n+1)).Adj (f x) (f y) := by
    intro x y h
    obtain ⟨a,ha⟩ := unique_bit.mp h
    refine unique_bit.mpr ⟨i.succAbove a, ?_⟩
    intro j
    by_cases hj : j = i
    · subst j
      simp [hf, Fin.ne_succAbove]
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
    rw [hg,hg,ha,Fin.succAbove_right_inj]
  exact ⟨⟨f,hadj⟩, Fin.insertNth_right_injective (α := fun _ => Bool) b, hf, hg⟩

theorem dart_injective {n : ℕ} {L : hypercube n →g hypercube (n+1)}
    (hL : Function.Injective L) : Function.Injective L.mapDart := by
  intro a b h
  exact Dart.ext _ _ (Prod.ext (hL (congrArg (fun d => d.fst) h))
    (hL (congrArg (fun d => d.snd) h)))

/-- Route the two smaller permutations independently. Input and output
switches cannot collide, although both types may occur in the same cut. -/
theorem glue {n : ℕ} (σ : Equiv.Perm (Fin (n+1) → Bool)) (i : Fin (n+1))
    (c : (Fin (n+1) → Bool) → Bool) (τ : Bool → Equiv.Perm (Fin n → Bool))
    (hr : ∀ b, IsRoutable n (τ b)) :
    let drop := fun (v : Fin (n+1) → Bool) (j : Fin n) => v (i.succAbove j)
    Function.Injective (fun v => (c v, drop v)) →
    (∀ u v, drop u = drop (σ v) → u i = c u ∨ σ v i = c v) →
    (∀ v, τ (c v) (drop v) = drop (σ v)) → IsRoutable (n+1) σ := by
  intro drop hin hsep ht
  choose L hi hb hj using layer i
  choose P hP using hr
  let A := fun v => L (c v) (drop v)
  let B := fun v => L (c v) (drop (σ v))
  have ho (v) : A v i = c v := hb _ _
  have he (v) : B v i = c v := hb _ _
  have hB (v) : drop (B v) = drop (σ v) := funext (hj _ _)
  have sides (v) : ∃ p : (hypercube (n+1)).Walk v (σ v),
      ∀ d ∈ p.darts,
        (d.fst = v ∧ d.snd = A v ∧ d.fst i ≠ d.snd i) ∨
        (d.fst i = c v ∧ d.snd i = c v ∧
          ∃ e ∈ (P (c v) (drop v)).darts, (L (c v)).mapDart e = d) ∨
        (d.fst = B v ∧ d.snd = σ v ∧ d.fst i ≠ d.snd i) := by
    obtain ⟨a,ha⟩ := switch i v (A v) (fun j => (hj (c v) (drop v) j).symm)
    obtain ⟨b,hb'⟩ := switch i (B v) (σ v) (hj (c v) (drop (σ v)))
    have hv : L (c v) (τ (c v) (drop v)) = B v := congrArg (L (c v)) (ht v)
    let m := ((P (c v) (drop v)).map (L (c v))).copy (show _ = A v from rfl) hv
    refine ⟨a.append (m.append b), ?_⟩
    intro d hd
    simp only [m, Walk.darts_append, Walk.darts_copy, Walk.darts_map, List.mem_append,
      List.mem_map] at hd
    rcases hd with hd | (⟨e,hm,rfl⟩ | hd)
    · exact Or.inl (ha d hd)
    · exact Or.inr (Or.inl ⟨hb _ _,hb _ _,e,hm,rfl⟩)
    · exact Or.inr (Or.inr (hb' d hd))
  choose W hW using sides
  have cross (u v) (d : (hypercube (n+1)).Dart)
      (hu : d.fst = u ∧ d.snd = A u ∧ d.fst i ≠ d.snd i)
      (hv : d.fst = B v ∧ d.snd = σ v ∧ d.fst i ≠ d.snd i) : False := by
    have hx : drop u = drop (σ v) := (congrArg drop (hu.1.symm.trans hv.1)).trans (hB v)
    rcases hsep u v hx with h | h
    · exact hu.2.2 (by rw [hu.1,hu.2.1,ho,h])
    · exact hv.2.2 (by rw [hv.1,hv.2.1,he,h])
  refine ⟨W, ?_⟩
  intro u v huv d hu hv
  rcases hW u d hu with hu | hu | hu <;> rcases hW v d hv with hv | hv | hv
  · exact huv (hu.1.symm.trans hv.1)
  · exact hu.2.2 (hv.1.trans hv.2.1.symm)
  · exact cross u v d hu hv
  · exact hv.2.2 (hu.1.trans hu.2.1.symm)
  · have hc := hu.1.symm.trans hv.1
    have hne : drop u ≠ drop v := fun h => huv (hin (Prod.ext hc h))
    obtain ⟨a,ha,ha'⟩ := hu.2.2
    obtain ⟨b,hb',hb''⟩ := hv.2.2
    rw [hc] at ha ha'
    have hab := dart_injective (hi (c v)) (ha'.trans hb''.symm)
    exact hP (c v) (drop u) (drop v) hne ha (hab.symm ▸ hb')
  · exact hv.2.2 (hu.1.trans hu.2.1.symm)
  · exact cross v u d hv hu
  · exact hu.2.2 (hv.1.trans hv.2.1.symm)
  · exact huv (σ.injective (hu.2.1.symm.trans hv.2.1))

theorem main : H1 → H2 → H3 → OMA.R_wp_szymanski_s_conjecture_R1.H2 := by
  intro h1 h2 h3
  have all (n : ℕ) : ∀ σ : Equiv.Perm (Fin n → Bool), IsRoutable n σ := by
    induction n with
    | zero => exact OMA.R_wp_szymanski_s_conjecture_R1.n_zero
    | succ n ih =>
      intro σ
      by_cases h : ∃ (i : Fin (n+1)) (c : (Fin (n+1) → Bool) → Bool),
          let drop := fun (v : Fin (n+1) → Bool) (j : Fin n) => v (i.succAbove j)
          Function.Injective (fun v => (c v, drop v)) ∧
          Function.Injective (fun v => (c v, drop (σ v))) ∧
          ∀ u v, drop u = drop (σ v) → u i = c u ∨ σ v i = c v
      · obtain ⟨i,c,hs,ht,hsep⟩ := h
        obtain ⟨τ,hτ⟩ := h1 n σ i c hs ht
        exact glue σ i c τ (fun b => ih (τ b)) hs hsep hτ
      · rcases lt_or_ge n 4 with hlt | hge
        · exact h2 n hlt σ h
        · exact h3 n hge σ h
  exact fun n _ => all n

end OMA.R_wp_szymanski_s_conjecture_R1_H2_R3

