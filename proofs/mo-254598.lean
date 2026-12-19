import OMAStatements.S_mo_254598
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card

open OMA.S_mo_254598

namespace OMA.P_mo_254598

theorem smext {a b : Nat} {f g : SimplexMap a b}
    (h : ∀ i, (f.toFun i).val = (g.toFun i).val) : f = g := by
  cases f
  cases g
  congr
  funext i
  exact Fin.ext (h i)

theorem deg_map (S : SSet) (v : S.obj 0) {a b : Nat} (f : SimplexMap a b) :
    S.map f (degPt S v b) = degPt S v a := by
  unfold degPt
  rw [← S.map_comp]
  rfl

theorem factor {a m : Nat} (f : SimplexMap a (m+1)) (j : Fin (m+2))
    (hj : ∀ i, f.toFun i ≠ j) :
    ∃ g : SimplexMap a m, f = SimplexMap.comp (faceSimplexMap m j) g := by
  have ne (i : Fin (a+1)) : (f.toFun i).val ≠ j.val := fun h => hj i (Fin.ext h)
  let g : SimplexMap a m := {
    toFun i := ⟨if (f.toFun i).val < j.val then (f.toFun i).val else (f.toFun i).val - 1, by
      have hi := (f.toFun i).isLt
      have hn := ne i
      have hJ := j.isLt
      split <;> omega⟩
    mono i l h := by
      have hl := f.mono i l h
      have hi := ne i
      have hj := ne l
      dsimp only
      split <;> split <;> omega }
  refine ⟨g, smext (fun i => ?_)⟩
  have hi := ne i
  simp only [SimplexMap.comp, faceSimplexMap, g]
  split <;> (try split) <;> simp only [Fin.val_mk] at * <;> omega

theorem miss {a m : Nat} (f : SimplexMap a (m+1)) (i₀ : Fin (m+2)) (h : a < m) :
    ∃ j : Fin (m+2), j ≠ i₀ ∧ ∀ i, f.toFun i ≠ j := by
  classical
  by_contra! hn
  have hs : Finset.univ.erase i₀ ⊆ Finset.univ.image f.toFun := by
    intro j hj
    obtain ⟨i, hi⟩ := hn j (Finset.mem_erase.mp hj).1
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
  have hc := (Finset.card_le_card hs).trans Finset.card_image_le
  rw [Finset.card_erase_of_mem (Finset.mem_univ _)] at hc
  simp at hc
  omega

theorem missOne {a m : Nat} (f : SimplexMap a (m+1)) (h : a < m+1) :
    ∃ j : Fin (m+2), ∀ i, f.toFun i ≠ j := by
  classical
  by_contra! hn
  have hc := Fintype.card_le_of_surjective f.toFun hn
  simp at hc
  omega

theorem reduced (S : SSet) (n : Nat) (v : S.obj 0) :
    IsNReduced (eilenbergSub S n v) n (eilenbergPt S n v) := by
  intro k hk x
  apply Subtype.ext
  change x.1 = degPt S v k
  simpa only [S.map_id] using x.2 k hk (SimplexMap.id k)

theorem dpt (S : SSet) (n : Nat) (v : S.obj 0) (k : Nat) :
    (degPt (eilenbergSub S n v) (eilenbergPt S n v) k).1 = degPt S v k := rfl

theorem kan (S : SSet) (n : Nat) (v : S.obj 0) (hK : IsKanComplex S) :
    IsKanComplex (eilenbergSub S n v) := by
  intro m i₀ H
  by_cases hm : m ≤ n
  · refine ⟨degPt (eilenbergSub S n v) (eilenbergPt S n v) (m+1), fun j hj => ?_⟩
    rw [deg_map, reduced S n v m hm (H.faces j hj)]
  let H' : Horn S m i₀ := ⟨fun j hj => (H.faces j hj).1, fun k i j hi hj g h he =>
    congrArg Subtype.val (H.compat k i j hi hj g h he)⟩
  obtain ⟨x, hx⟩ := hK m i₀ H'
  refine ⟨⟨x, fun k hk f => ?_⟩, fun j hj => Subtype.ext (hx j hj)⟩
  obtain ⟨j, hj, hmj⟩ := miss f i₀ (by omega)
  obtain ⟨g, rfl⟩ := factor f j hmj
  rw [S.map_comp, hx j hj]
  exact (H.faces j hj).2 k hk g

theorem fill (S : SSet) (n : Nat) (v : S.obj 0) (m : Nat)
    (B : Boundary (eilenbergSub S n v) m)
    (h : ∃ x : S.obj (m+1), ∀ j, S.map (faceSimplexMap m j) x = (B.faces j).1) :
    ∃ x : (eilenbergSub S n v).obj (m+1), ∀ j, (eilenbergSub S n v).map (faceSimplexMap m j) x = B.faces j := by
  by_cases hm : m ≤ n
  · refine ⟨degPt (eilenbergSub S n v) (eilenbergPt S n v) (m+1), fun j => ?_⟩
    rw [deg_map, reduced S n v m hm (B.faces j)]
  obtain ⟨x, hx⟩ := h
  refine ⟨⟨x, fun k hk f => ?_⟩, fun j => Subtype.ext (hx j)⟩
  obtain ⟨j, hj⟩ := missOne f (by omega)
  obtain ⟨g, rfl⟩ := factor f j hj
  rw [S.map_comp, hx]
  exact (B.faces j).2 k hk g

def dup (m : Nat) : SimplexMap (m+1) m :=
  ⟨fun i => ⟨i.val - 1, by have := i.isLt; omega⟩, fun i j h => by dsimp; omega⟩

theorem dup_id (m : Nat) (j : Fin (m+2)) (hj : j.val ≤ 1) :
    SimplexMap.comp (dup m) (faceSimplexMap m j) = SimplexMap.id m := by
  apply smext
  intro i
  simp only [SimplexMap.comp, dup, faceSimplexMap, SimplexMap.id]
  split <;> simp_all <;> omega

theorem sphere (S : SSet) (n : Nat) (v : S.obj 0) (hC : IsNConnected S n v)
    (m : Nat) (x : S.obj m) (hx : IsPointedSphere S v m x) :
    ∃ (τ : (eilenbergSub S n v).obj m) (h : S.obj (m+1)),
      S.map (faceSimplexMap m ⟨0, Nat.zero_lt_succ _⟩) h = x ∧
      ∀ j : Fin (m+2), j.val ≠ 0 →
        S.map (faceSimplexMap m j) h = if j.val = 1 then τ.1 else degPt S v m := by
  by_cases hm : m ≤ n
  · obtain ⟨h, h0, hh⟩ := hC m hm x hx
    refine ⟨degPt (eilenbergSub S n v) (eilenbergPt S n v) m, h, h0, fun j hj => ?_⟩
    rw [hh j hj, dpt]
    split <;> rfl
  cases m with
  | zero => omega
  | succ m =>
    change ∀ j : Fin (m+2), S.map (faceSimplexMap m j) x = degPt S v m at hx
    have hxsub : ∀ k, k ≤ n → ∀ f : SimplexMap k (m+1), S.map f x = degPt S v k := by
      intro k hk f
      obtain ⟨j, hj⟩ := missOne f (by omega)
      obtain ⟨g, rfl⟩ := factor f j hj
      rw [S.map_comp, hx, deg_map]
    refine ⟨⟨x, hxsub⟩, S.map (dup (m+1)) x, ?_, fun j hj => ?_⟩
    · rw [← S.map_comp, dup_id _ _ (by change 0 ≤ 1; omega), S.map_id]
    rw [← S.map_comp]
    by_cases h1 : j.val = 1
    · rw [if_pos h1, dup_id _ _ (by omega), S.map_id]
    rw [if_neg h1]
    let l : Fin (m+2) := ⟨j.val - 1, by have := j.isLt; omega⟩
    have hl (i : Fin (m+2)) : (SimplexMap.comp (dup (m+1)) (faceSimplexMap (m+1) j)).toFun i ≠ l := by
      intro he
      have he' := congrArg Fin.val he
      simp only [SimplexMap.comp, dup, faceSimplexMap, l] at he'
      split at he' <;> simp only [Fin.val_mk] at he' <;> omega
    obtain ⟨g, hg⟩ := factor _ l hl
    rw [hg, S.map_comp, hx, deg_map]

theorem cell_reduced (d : Nat) (A : Type) (n : Nat) (h : n < d) :
    IsNReduced (cellSSet d A) n none := by
  intro k hk x
  have hn : ∀ f : SimplexMap k d, ¬ isSurjSimplex f := by
    intro f hf
    have hc := Fintype.card_le_of_surjective f.toFun hf
    simp at hc
    omega
  cases x with
  | none => rfl
  | some af => exact False.elim (hn af.2.1 af.2.2)

end OMA.P_mo_254598

open OMA.P_mo_254598

theorem OMA.solution : type_of% @OMA.S_mo_254598.main := by
  exact ⟨reduced, kan, fun S n v _ hC => ⟨fill S n v, sphere S n v hC⟩,
    fun N G => cell_reduced 1 _ 0 (by decide), cell_reduced 2 Bool 1 (by decide)⟩
