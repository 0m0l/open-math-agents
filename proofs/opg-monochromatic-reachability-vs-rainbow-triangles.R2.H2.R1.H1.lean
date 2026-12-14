import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1
import Mathlib

/-!
Sands–Sauer–Woodrow for tournaments whose arcs use at most two colours: some vertex reaches
every other vertex by a monochromatic directed path.

Proof by strong induction on a finite vertex set `S` (reachability is taken inside `S`).
Suppose `S` has no such source. For each `v ∈ S` the induction hypothesis gives a source
`s v` of `S \ {v}`. As `s v` is not a source of `S`, it does not reach `v`; so the arc
between them is `v → s v`. Put `w = s v`, `u = s w`. Then `u ≠ v` and `u` reaches `v` by a
path of some colour `c`. If `c` were the colour of `v → w`, then `u` would reach `w`. If
`c` were the colour of `w → u`, then `w` would reach `v`. With only two colours available,
the arcs `v → s v` and `s v → s (s v)` have the same colour. Along an orbit of `s` all arcs
`s^i v → s^(i+1) v` thus have one colour. The orbit repeats, `s^i v₀ = s^j v₀` with `i < j`,
so `s (s^i v₀)` reaches `s^i v₀` by a monochromatic path, a contradiction.
The other hypotheses of the step are not needed.
-/

namespace OMA.P_ssw_two_colours

open Relation

variable {V : Type}

/-- Monochromatic steps of colour `k` inside the vertex set `S`. -/
def RS (G : Digraph V) (col : V → V → Fin 3) (S : Finset V) (k : Fin 3) (x y : V) : Prop :=
  x ∈ S ∧ y ∈ S ∧ G.Adj x y ∧ col x y = k

lemma tg_mono {G : Digraph V} {col : V → V → Fin 3} {S T : Finset V} (h : S ⊆ T) {k : Fin 3}
    {x y : V} (hp : TransGen (RS G col S k) x y) : TransGen (RS G col T k) x y := by
  induction hp with
  | single hab => exact TransGen.single ⟨h hab.1, h hab.2.1, hab.2.2⟩
  | tail _ hab ih => exact TransGen.tail ih ⟨h hab.1, h hab.2.1, hab.2.2⟩

lemma tg_ne {G : Digraph V} {col : V → V → Fin 3} {S : Finset V} {c₀ : Fin 3}
    (hc : ∀ a b, G.Adj a b → col a b ≠ c₀) {k : Fin 3} {x y : V}
    (hp : TransGen (RS G col S k) x y) : k ≠ c₀ := by
  induction hp with
  | single h => exact h.2.2.2 ▸ hc _ _ h.2.2.1
  | tail _ _ ih => exact ih

lemma fin3 (a b c d : Fin 3) (ha : a ≠ d) (hb : b ≠ d) (hcd : c ≠ d) (h1 : c ≠ a)
    (h2 : c ≠ b) : a = b := by
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  simp only [ne_eq, Fin.ext_iff] at *
  omega

lemma tg_forget {G : Digraph V} {col : V → V → Fin 3} {S : Finset V} {k : Fin 3} {x y : V}
    (hp : TransGen (RS G col S k) x y) :
    TransGen (fun x y => G.Adj x y ∧ col x y = k) x y := by
  induction hp with
  | single h => exact TransGen.single ⟨h.2.2.1, h.2.2.2⟩
  | tail _ h ih => exact TransGen.tail ih ⟨h.2.2.1, h.2.2.2⟩

theorem ssw [DecidableEq V] (G : Digraph V)
    (col : V → V → Fin 3) (hT : OMA.S_opg_monochromatic_reachability_vs_rainbow_triangles.IsTournament G)
    (c₀ : Fin 3) (hc : ∀ a b, G.Adj a b → col a b ≠ c₀) :
    ∀ S : Finset V, S.Nonempty →
      ∃ v ∈ S, ∀ w ∈ S, w ≠ v → ∃ k, TransGen (RS G col S k) v w := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
  intro hne
  by_contra hno
  -- every vertex `v` of `S` has a source `s v` of `S.erase v`
  have hex : ∀ v ∈ S, ∃ u ∈ S.erase v, ∀ w ∈ S.erase v, w ≠ u →
      ∃ k, TransGen (RS G col (S.erase v) k) u w := by
    intro v hv
    apply ih _ (Finset.erase_ssubset hv)
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    apply hno
    refine ⟨v, hv, fun w hw hwv => ?_⟩
    have : w ∈ S.erase v := Finset.mem_erase.mpr ⟨hwv, hw⟩
    rw [he] at this
    exact absurd this (Finset.notMem_empty w)
  have : Nonempty V := ⟨hne.choose⟩
  choose! s hs1 hs2 using hex
  have sS : ∀ v ∈ S, s v ∈ S := fun v hv => Finset.mem_of_mem_erase (hs1 v hv)
  have sne : ∀ v ∈ S, s v ≠ v := fun v hv => Finset.ne_of_mem_erase (hs1 v hv)
  have reach : ∀ v ∈ S, ∀ w ∈ S, w ≠ v → w ≠ s v → ∃ k, TransGen (RS G col S k) (s v) w := by
    intro v hv w hw h1 h2
    obtain ⟨k, hk⟩ := hs2 v hv w (Finset.mem_erase.mpr ⟨h1, hw⟩) h2
    exact ⟨k, tg_mono (Finset.erase_subset v S) hk⟩
  have noback : ∀ v ∈ S, ∀ k, ¬ TransGen (RS G col S k) (s v) v := by
    intro v hv k hk
    apply hno
    refine ⟨s v, sS v hv, fun w hw hws => ?_⟩
    by_cases hwv : w = v
    · subst hwv; exact ⟨k, hk⟩
    · exact reach v hv w hw hwv hws
  have adj : ∀ v ∈ S, G.Adj v (s v) := by
    intro v hv
    by_contra hna
    have h' : G.Adj (s v) v := by
      by_contra h2
      exact hna ((hT.2 v (s v) (sne v hv).symm).mpr h2)
    exact noback v hv _ (TransGen.single ⟨sS v hv, hv, h', rfl⟩)
  have same : ∀ v ∈ S, col (s v) (s (s v)) = col v (s v) := by
    intro v hv
    have hw := sS v hv
    have hu := sS (s v) hw
    have hvw := adj v hv
    have hwu := adj (s v) hw
    have huv : v ≠ s (s v) := by
      intro he
      rw [← he] at hwu
      exact ((hT.2 v (s v) (sne v hv).symm).mp hvw) hwu
    obtain ⟨c, hcp⟩ := reach (s v) hw v hv (sne v hv).symm huv
    have c1 : c ≠ col v (s v) := by
      intro he
      exact noback (s v) hw c (TransGen.tail hcp ⟨hv, hw, hvw, he.symm⟩)
    have c2 : c ≠ col (s v) (s (s v)) := by
      intro he
      exact noback v hv c (TransGen.head ⟨hw, hu, hwu, he.symm⟩ hcp)
    exact (fin3 _ _ c (c₀) (hc _ _ hvw) (hc _ _ hwu) (tg_ne hc hcp) c1 c2).symm
  obtain ⟨v₀, hv₀⟩ := hne
  have orbS : ∀ i, s^[i] v₀ ∈ S := by
    intro i
    induction i with
    | zero => exact hv₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact sS _ ih
  have colc : ∀ i, col (s^[i] v₀) (s^[i + 1] v₀) = col v₀ (s v₀) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply' s (i + 1), Function.iterate_succ_apply' s i]
      rw [Function.iterate_succ_apply'] at ih
      rw [same _ (orbS i), ih]
  have path : ∀ a d, TransGen (RS G col S (col v₀ (s v₀))) (s^[a] v₀) (s^[a + d + 1] v₀) := by
    intro a d
    induction d with
    | zero =>
      refine TransGen.single ⟨orbS a, orbS _, ?_, colc a⟩
      rw [show a + 0 + 1 = a + 1 by omega, Function.iterate_succ_apply']
      exact adj _ (orbS a)
    | succ d ih =>
      refine TransGen.tail ih ⟨orbS _, orbS _, ?_, ?_⟩
      · rw [show a + (d + 1) + 1 = (a + d + 1) + 1 by omega,
          Function.iterate_succ_apply' s (a + d + 1)]
        exact adj _ (orbS _)
      · rw [show a + (d + 1) + 1 = (a + d + 1) + 1 by omega]
        exact colc _
  -- the orbit repeats
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (S.card + 1)) (t := S) (f := fun i => s^[i] v₀)
    (by simp) (fun i _ => orbS i)
  have heq' : s^[i] v₀ = s^[j] v₀ := heq
  clear heq
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi (Ne.symm hij) heq'.symm (by omega)
  have hv := orbS i
  have hsv : s (s^[i] v₀) = s^[i + 1] v₀ := (Function.iterate_succ_apply' s i v₀).symm
  by_cases hj1 : j = i + 1
  · subst hj1
    exact sne _ hv (hsv.trans heq'.symm)
  · have hp := path (i + 1) (j - i - 2)
    rw [show i + 1 + (j - i - 2) + 1 = j by omega, ← heq', ← hsv] at hp
    exact noback _ hv _ hp

end OMA.P_ssw_two_colours

theorem OMA.solution :
    OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1.H1 := by
  intro V _ _ G col _ hT _ _ ⟨c₀, hc⟩
  classical
  right
  obtain ⟨v, -, hv⟩ := OMA.P_ssw_two_colours.ssw G col hT c₀ hc Finset.univ Finset.univ_nonempty
  refine ⟨v, fun w hw => ?_⟩
  obtain ⟨k, hk⟩ := hv w (Finset.mem_univ w) hw
  exact ⟨k, OMA.P_ssw_two_colours.tg_forget hk⟩
