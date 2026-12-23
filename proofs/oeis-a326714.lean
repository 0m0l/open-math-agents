import OMAStatements.S_oeis_a326714
import Mathlib

open Finset
open scoped Sym2
open OMA.S_oeis_a326714

namespace FourVertexCounts

private noncomputable def signEdge {V : Type} (G : SimpleGraph V) (u v : V) : ℤ := by
  classical
  exact if G.Adj u v then 1 else -1

private noncomputable def toggle {V : Type} (a b : V) (hab : a ≠ b)
    (G : SimpleGraph V) : SimpleGraph V := by
  classical
  exact {
    Adj := fun x y => if s(x,y) = s(a,b) then ¬ G.Adj x y else G.Adj x y
    symm := ⟨fun x y => by rw [Sym2.eq_swap (a := y) (b := x), G.adj_comm y x]; exact id⟩
    loopless := ⟨fun x => by
      have h : s(x,x) ≠ s(a,b) := by rw [ne_eq, Sym2.eq_iff]; grind
      simp [h]⟩ }

private theorem toggle_twice {V : Type} (a b : V) (hab : a ≠ b) (G : SimpleGraph V) :
    toggle a b hab (toggle a b hab G) = G := by
  classical
  ext x y
  by_cases h : s(x,y) = s(a,b) <;> simp only [toggle, h, if_true, if_false, not_not]

-- Flipping a fixed edge pairs each labeled pattern with one of opposite sign.
private theorem toggled_sum (a b : Fin 4) (hab : a ≠ b) (F : SimpleGraph (Fin 4) → ℤ)
    (hF : ∀ H, F (toggle a b hab H) = -F H) : ∑ H, F H = 0 := by
  classical
  let e : Equiv.Perm (SimpleGraph (Fin 4)) :=
    ⟨toggle a b hab, toggle a b hab, toggle_twice a b hab, toggle_twice a b hab⟩
  have h := Equiv.sum_comp e F
  change (∑ H, F (toggle a b hab H)) = _ at h
  simp only [hF, Finset.sum_neg_distrib] at h
  omega

-- Four-vertex symmetry gives every fiber of the induced-pattern map the same size.
private theorem embedding_sum {m : ℕ} (G : SimpleGraph (Fin m)) (hG : isKSymmetric 4 G)
    (F : SimpleGraph (Fin 4) → ℤ) (hF : ∑ H, F H = 0) :
    ∑ f : Fin 4 ↪ Fin m, F (G.comap f) = 0 := by
  classical
  let pull (f : Fin 4 ↪ Fin m) := G.comap f
  have hcard (H : SimpleGraph (Fin 4)) :
      (univ.filter fun f => pull f = H).card = inducedCount (⊥ : SimpleGraph (Fin 4)) G := by
    have eqn : (univ.filter fun f => pull f = H).card = inducedCount H G := by
      unfold inducedCount
      apply congrArg Finset.card
      apply filter_congr
      intro f _
      exact ⟨fun h i j => by rw [← h]; rfl, fun h => SimpleGraph.ext (funext fun i => funext fun j => propext (h i j).symm)⟩
    rw [eqn]
    have h := (hG H).trans (hG ⊥).symm
    exact Nat.eq_of_mul_eq_mul_right (by positivity) h
  change ∑ f, F (pull f) = 0
  rw [← Finset.sum_fiberwise' univ pull F]
  simp only [sum_const, hcard, nsmul_eq_mul, ← mul_sum, hF, mul_zero]

-- Each injection of four vertices extends to the same number of relabelings.
private theorem perm_sum {m : ℕ} (G : SimpleGraph (Fin m)) (hG : isKSymmetric 4 G)
    (e : Fin 4 ↪ Fin m) (F : SimpleGraph (Fin 4) → ℤ) (hF : ∑ H, F H = 0) :
    ∑ p : Equiv.Perm (Fin m), F (G.comap (p ∘ e)) = 0 := by
  classical
  let val (f : Fin 4 ↪ Fin m) := F (G.comap f)
  let total (f : Fin 4 ↪ Fin m) := ∑ p : Equiv.Perm (Fin m), val (f.trans p.toEmbedding)
  have heq (f : Fin 4 ↪ Fin m) : total f = total e := by
    obtain ⟨r, hr⟩ := Equiv.Perm.exists_extending_pair e f e.injective f.injective
    have hh (p : Equiv.Perm (Fin m)) :
        f.trans p.toEmbedding = e.trans (p * r).toEmbedding := by
      apply Function.Embedding.ext
      intro i
      exact congrArg p (hr i).symm
    simpa only [total, hh, Equiv.coe_mulRight] using
      Equiv.sum_comp (Equiv.mulRight r) (fun p : Equiv.Perm (Fin m) => val (e.trans p.toEmbedding))
  have ht (p : Equiv.Perm (Fin m)) : (∑ f : Fin 4 ↪ Fin m, val (f.trans p.toEmbedding)) = 0 := by
    let act : Equiv.Perm (Fin 4 ↪ Fin m) :=
      ⟨fun f => f.trans p.toEmbedding, fun f => f.trans p.symm.toEmbedding,
        fun f => by ext; simp, fun f => by ext; simp⟩
    exact (Equiv.sum_comp act val).trans (embedding_sum G hG F hF)
  have z : ∑ f, total f = 0 := by
    simp only [total]
    rw [sum_comm]
    simp [ht]
  simp only [heq, sum_const, nsmul_eq_mul, mul_eq_zero] at z
  have : Nonempty (Fin 4 ↪ Fin m) := ⟨e⟩
  exact z.resolve_left (by exact_mod_cast Fintype.card_ne_zero)

private theorem cover {m : ℕ} (hm : 4 ≤ m) (q : Fin 4 → Fin m) :
    ∃ (e : Fin 4 ↪ Fin m) (i : Fin 4 → Fin 4), ∀ j, e (i j) = q j := by
  classical
  obtain ⟨s, hs, _, hc⟩ := Finset.exists_subsuperset_card_eq
    (s := univ.image q) (t := univ) (subset_univ _) (n := 4)
    (by simpa using card_image_le (s := univ) (f := q)) (by simpa using hm)
  let z := s.equivFinOfCardEq hc
  let f (j : Fin 4) : s := ⟨q j, hs (mem_image_of_mem _ (mem_univ j))⟩
  exact ⟨z.symm.toEmbedding.trans (Function.Embedding.subtype _), fun j => z (f j),
    fun j => congrArg Subtype.val (z.symm_apply_apply (f j))⟩

private theorem sign_toggle (H : SimpleGraph (Fin 4)) (a b : Fin 4) (hab : a ≠ b) :
    signEdge (toggle a b hab H) a b = -signEdge H a b := by
  classical
  by_cases h : H.Adj a b <;> simp [signEdge, toggle, h]

private theorem sign_toggle_other (H : SimpleGraph (Fin 4)) (a b c d : Fin 4) (hab : a ≠ b)
    (hne : s(c,d) ≠ s(a,b)) : signEdge (toggle a b hab H) c d = signEdge H c d := by
  classical
  simp only [signEdge, toggle, if_neg hne]

-- Any two unordered pairs fit inside four vertices, even if they share an endpoint.
private theorem balanced {m : ℕ} (hm : 4 ≤ m) (G : SimpleGraph (Fin m)) (hG : isKSymmetric 4 G)
    (a b c d : Fin m) (hab : a ≠ b) (hne : s(c,d) ≠ s(a,b)) :
    (∑ p : Equiv.Perm (Fin m), signEdge G (p a) (p b)) = 0 ∧
    (∑ p : Equiv.Perm (Fin m), signEdge G (p a) (p b) * signEdge G (p c) (p d)) = 0 := by
  classical
  obtain ⟨e, j, hj⟩ := cover hm ![a,b,c,d]
  have h0 : e (j 0) = a := hj 0
  have h1 : e (j 1) = b := hj 1
  have h2 : e (j 2) = c := hj 2
  have h3 : e (j 3) = d := hj 3
  have hjn : j 0 ≠ j 1 := fun h => hab (h0.symm.trans ((congrArg e h).trans h1))
  have hjd : s(j 2,j 3) ≠ s(j 0,j 1) := by
    intro h
    exact hne (by simpa only [Sym2.map_mk, h0, h1, h2, h3] using congrArg (Sym2.map e) h)
  constructor
  · have z := perm_sum G hG e (fun H => signEdge H (j 0) (j 1))
      (toggled_sum _ _ hjn _ fun H => sign_toggle H _ _ hjn)
    change (∑ p : Equiv.Perm (Fin m), signEdge G (p (e (j 0))) (p (e (j 1)))) = 0 at z
    simpa only [h0, h1] using z
  · have z := perm_sum G hG e (fun H => signEdge H (j 0) (j 1) * signEdge H (j 2) (j 3))
      (toggled_sum _ _ hjn _ fun H => by
        simp only [sign_toggle _ _ _ hjn, sign_toggle_other _ _ _ _ _ hjn hjd, neg_mul])
    change (∑ p : Equiv.Perm (Fin m), signEdge G (p (e (j 0))) (p (e (j 1))) *
      signEdge G (p (e (j 2))) (p (e (j 3)))) = 0 at z
    simpa only [h0, h1, h2, h3] using z

-- Correlate one signed edge with the total signed edge count, which is fixed under relabeling.
private theorem impossible {m : ℕ} (hm : 4 ≤ m) (G : SimpleGraph (Fin m))
    (hG : isKSymmetric 4 G) : False := by
  classical
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  let sg (p : Equiv.Perm (Fin m)) (v w : Fin m) := signEdge G (p v) (p w)
  let cor (v w : Fin m) := ∑ p : Equiv.Perm (Fin m), sg p a b * sg p v w
  have mean : (∑ p, sg p a b) = 0 :=
    (balanced hm G hG a b a a hab (by rw [ne_eq, Sym2.eq_iff]; grind)).1
  have square (p : Equiv.Perm (Fin m)) : sg p a b * sg p a b = 1 := by
    dsimp [sg, signEdge]
    split <;> norm_num
  have pos : 0 < cor a b := by
    simp only [cor, square, sum_const, nsmul_eq_mul, mul_one]
    positivity
  have nonneg (v w : Fin m) : 0 ≤ cor v w := by
    by_cases h : s(v,w) = s(a,b)
    · rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact pos.le
      · have sw (p : Equiv.Perm (Fin m)) : sg p b a = sg p a b := by
          simp only [sg, signEdge, G.adj_comm (p b) (p a)]
        simpa only [cor, sw] using pos.le
    · exact le_of_eq (balanced hm G hG a b v w hab h).2.symm
  have positiveSum : 0 < ∑ v, ∑ w, cor v w := by
    exact sum_pos' (fun v _ => sum_nonneg fun w _ => nonneg v w)
      ⟨a, mem_univ _, sum_pos' (fun w _ => nonneg a w) ⟨b, mem_univ _, pos⟩⟩
  have invariant (p : Equiv.Perm (Fin m)) :
      (∑ v, ∑ w, sg p v w) = ∑ v, ∑ w, signEdge G v w := by
    calc
      _ = ∑ v, ∑ w, signEdge G (p v) w := sum_congr rfl fun v _ => Equiv.sum_comp p _
      _ = _ := Equiv.sum_comp p (fun v => ∑ w, signEdge G v w)
  have swapSum (v : Fin m) : (∑ w, cor v w) = ∑ p, ∑ w, sg p a b * sg p v w := sum_comm
  simp_rw [swapSum] at positiveSum
  rw [sum_comm] at positiveSum
  simp_rw [← mul_sum, invariant] at positiveSum
  rw [← sum_mul, mean, zero_mul] at positiveSum
  exact lt_irrefl _ positiveSum

end FourVertexCounts

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a326714.main) := by
  intro h
  obtain ⟨hm, G, hG⟩ := (h 4 (by decide)).1
  exact FourVertexCounts.impossible hm G hG
