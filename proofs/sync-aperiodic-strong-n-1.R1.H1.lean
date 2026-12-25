import OMAReductions.R_sync_aperiodic_strong_n_1_R1
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset

/-!
# Proof of sync-aperiodic-strong-n-1.R1.H1 (Trahtman's Stable Partial Order Theorem)

Proves `OMA.R_sync_aperiodic_strong_n_1_R1.H1`: every strongly connected aperiodic
automaton with at least two states admits a nontrivial partial order preserved by
every transition letter.

Proof outline:
1. For states `a, b` let `C a b` be the set of off-diagonal pairs reachable from `(a, b)`.
   Choose an off-diagonal pair `(p, q)` minimizing the size of `C p q`. Then `R = C p q` is closed
   under words (up to collapsing to the diagonal) and every pair of `R` reaches `(p, q)`
   back, since its own cone is a subset of `R` of at least the same size.
2. Among all words fixing both `p` and `q`, choose `w0` minimizing the image size and let
   `S = im(w0)`. If `w0 ++ u ++ w0 ++ v` fixes `p` and `q`, its image has size at most
   that of `S` under `u ++ w0`, so by minimality `u ++ w0` is injective on `S`; it maps
   `S` into `S`, and aperiodicity then forces it to be the identity on `S`.
   With `u = v = []` this shows that `w0` is the identity on `S`.
3. For `(a, b) ∈ R` with `a, b ∈ S`, take words `u, v` carrying `(p, q) ↦ (a, b) ↦ (p, q)`.
   Then `w0 ++ u ++ w0 ++ v` fixes `p` and `q`, and step 2 gives `a = p`.
4. The reflexive-transitive closure of `R` is the order: it is stable because `R` is closed
   under letters. For antisymmetry, a cycle through an edge `(x, z)` of `R` is mapped by a
   word sending `(x, z)` to `(p, q)` followed by `w0`; by step 3 every vertex of the image
   path starting at `z` stays at `q`, so `x` would be sent both to `p` and to `q`.
-/

section
open OMA.S_sync_aperiodic_strong_n_1 OMA.R_sync_aperiodic_strong_n_1_R1

theorem OMA.solution : OMA.R_sync_aperiodic_strong_n_1_R1.H1 := by
  intro n k δ hn _ haper
  classical
  let C (a b : Fin n) : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun (c, d) => c ≠ d ∧ ∃ w, act δ w a = c ∧ act δ w b = d
  obtain ⟨⟨p, q⟩, he0, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun e : Fin n × Fin n => e.1 ≠ e.2) (fun e => (C e.1 e.2).card)
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
  have hpq : p ≠ q := (Finset.mem_filter.1 he0).2
  have he : (p, q) ∈ C p q := Finset.mem_filter.2 ⟨Finset.mem_univ _, hpq, [], rfl, rfl⟩
  -- `R = C p q` is closed under words, up to collapsing to the diagonal.
  have hR : ∀ a b, (a, b) ∈ C p q → ∀ w, act δ w a ≠ act δ w b →
      (act δ w a, act δ w b) ∈ C p q := by
    intro a b h w hne
    obtain ⟨-, u, rfl, rfl⟩ := (Finset.mem_filter.1 h).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hne, u ++ w, act_append .., act_append ..⟩
  -- Every pair of `R` reaches `(p, q)` back: its cone is a subset of `R` at least as large as `R`.
  have hback : ∀ a b, (a, b) ∈ C p q → ∃ w, act δ w a = p ∧ act δ w b = q := fun a b h =>
    (Finset.mem_filter.1 (Finset.eq_of_subset_of_card_le (by
      rintro ⟨c, d⟩ h'
      obtain ⟨hcd, w, rfl, rfl⟩ := (Finset.mem_filter.1 h').2
      exact hR a b h w hcd)
      (hmin (a, b) (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2.1⟩)) ▸ he)).2.2
  -- A word fixing `p` and `q` with an image `S` of minimum size.
  obtain ⟨_, ⟨w0, hp, hq, rfl⟩, hm⟩ := wellFounded_lt.has_min
    {c | ∃ w, act δ w p = p ∧ act δ w q = q ∧ (Finset.univ.image (act δ w)).card = c}
    ⟨_, [], rfl, rfl, rfl⟩
  let S := Finset.univ.image (act δ w0)
  have hS : ∀ w x, act δ (w ++ w0) x ∈ S := fun w x =>
    Finset.mem_image.2 ⟨_, Finset.mem_univ _, (act_append ..).symm⟩
  have hid : ∀ u v, act δ (w0 ++ u ++ w0 ++ v) p = p → act δ (w0 ++ u ++ w0 ++ v) q = q →
      ∀ x ∈ S, act δ (u ++ w0) x = x := by
    intro u v h1 h2 x hx
    obtain ⟨s, hs⟩ := haper (u ++ w0)
    have : Set.InjOn (act δ (u ++ w0)) S := by
      rw [← Finset.card_image_iff]
      refine le_antisymm Finset.card_image_le ((not_lt.1 (hm _ ⟨_, h1, h2, rfl⟩)).trans ?_)
      rw [show act δ (w0 ++ u ++ w0 ++ v) = act δ v ∘ act δ (u ++ w0) ∘ act δ w0 from
        funext fun _ => by simp [act_append], ← Finset.image_image, ← Finset.image_image]
      exact Finset.card_image_le
    exact this.iterate (fun y _ => hS u y) s (hS u x) hx (iterate_absorb hs x)
  have hf : ∀ x ∈ S, act δ w0 x = x :=
    hid [] [] (by simp [act_append, hp]) (by simp [act_append, hq])
  -- The only pairs of `R` inside `S` start at `p`.
  have hU : ∀ a b, (a, b) ∈ C p q → a ∈ S → b ∈ S → a = p := by
    intro a b h ha hb
    obtain ⟨-, u, rfl, rfl⟩ := (Finset.mem_filter.1 h).2
    obtain ⟨v, hv1, hv2⟩ := hback _ _ h
    have := hid u v (by simp [act_append, hp, hf _ ha, hv1])
      (by simp [act_append, hq, hf _ hb, hv2]) p (hp ▸ hS [] p)
    rwa [act_append, hf _ ha] at this
  refine ⟨Relation.ReflTransGen fun x y => (x, y) ∈ C p q, fun _ => .refl,
    fun x y hxy hyx => ?_, fun _ _ _ => .trans,
    fun x y a h => h.rec .refl fun {b c} _ h ih =>
      if hd : δ b a = δ c a then hd ▸ ih else ih.tail (hR b c h [a] hd),
    p, q, hpq, .single he⟩
  rcases hxy.cases_head with rfl | ⟨z, hxz, hzy⟩
  · rfl
  obtain ⟨w, hwx, hwz⟩ := hback _ _ hxz
  have : act δ (w ++ w0) x = q := (hzy.trans hyx).rec (by rw [act_append, hwz, hq])
    fun _ h ih => of_not_not fun hne => hpq ((hU _ _ (hR _ _ h (w ++ w0) fun e => hne (e ▸ ih))
      (hS _ _) (hS _ _)).symm.trans ih)
  simp [act_append, hwx, hp, hpq] at this

end
