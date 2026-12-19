import OMAReductions.R_mo_425311_R1

/-!
# Three common tilings by lattice dominoes

Use a square for dominoes in two independent directions, subset sums when those
sums are distinct, and a 16-point pattern for the three directions of a triangle.
The square extends the interval construction from the MathOverflow question.
-/

namespace DominoTilings

open Finset OMA.S_mo_425311

private lemma mem_placement {ι : Type*} {a b x : Lattice} (p : ι × Fin 2 → Lattice)
    (hstep : ∀ i, p (i, 1) = p (i, 0) + (b - a)) (i : ι) :
    x ∈ (fun z : Lattice ↦ p (i, 0) - a + z) '' (({a, b} : Finset Lattice) : Set Lattice) ↔
      ∃ t : Fin 2, p (i, t) = x := by
  simp only [Set.mem_image, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, rfl | rfl, rfl⟩
    · exact ⟨0, by abel⟩
    · exact ⟨1, by rw [hstep]; abel⟩
  · rintro ⟨t, rfl⟩
    fin_cases t
    · exact ⟨a, Or.inl rfl, by abel⟩
    · refine ⟨b, Or.inr rfl, ?_⟩
      change p (i, 0) - a + b = p (i, 1)
      rw [hstep]
      abel

private lemma pair_tiling {ι : Type*} [Fintype ι] (a b : Lattice) (p : ι × Fin 2 → Lattice)
    (hp : Function.Injective p) (hstep : ∀ i, p (i, 1) = p (i, 0) + (b - a)) :
    TilesByTranslation {a, b} (univ.image p) := by
  classical
  unfold TilesByTranslation
  refine ⟨univ.image (fun i ↦ p (i, 0) - a), ?_, ?_⟩
  · intro s hs t ht hst
    obtain ⟨i, -, rfl⟩ := mem_image.mp hs
    obtain ⟨j, -, rfl⟩ := mem_image.mp ht
    refine Set.disjoint_left.mpr fun x hx hy ↦ ?_
    obtain ⟨u, hu⟩ := (mem_placement p hstep i).mp hx
    obtain ⟨v, hv⟩ := (mem_placement p hstep j).mp hy
    have hij := congrArg Prod.fst (hp (hu.trans hv.symm))
    exact hst (congrArg (fun k ↦ p (k, 0) - a) hij)
  · ext x
    simp only [mem_coe, mem_image, mem_univ, true_and, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨i, u⟩, rfl⟩
      refine ⟨p (i, 0) - a, ⟨i, rfl⟩, ?_⟩
      exact (mem_placement p hstep i).mpr ⟨u, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, hi⟩
      obtain ⟨u, hu⟩ := (mem_placement p hstep i).mp hi
      exact ⟨(i, u), hu⟩

private lemma image_of_equiv {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq α]
    (e : ι ≃ κ) (f : κ → α) :
    univ.image (f ∘ e) = univ.image f := by
  ext x
  simp only [mem_image, mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, by simpa using hj⟩⟩

private def linear (u v : Lattice) : Lattice →+ Lattice where
  toFun z := (z.1 * u.1 + z.2 * v.1, z.1 * u.2 + z.2 * v.2)
  map_zero' := by simp
  map_add' x y := by
    apply Prod.ext <;> simp <;> ring

private lemma linear_injective {u v : Lattice} (det : u.1 * v.2 - u.2 * v.1 ≠ 0) :
    Function.Injective (linear u v) := by
  intro x y h
  have h₁ : x.1 * u.1 + x.2 * v.1 = y.1 * u.1 + y.2 * v.1 := congrArg Prod.fst h
  have h₂ : x.1 * u.2 + x.2 * v.2 = y.1 * u.2 + y.2 * v.2 := congrArg Prod.snd h
  have hx : (x.1 - y.1) * (u.1 * v.2 - u.2 * v.1) = 0 := by
    linear_combination v.2 * h₁ - v.1 * h₂
  have hy : (x.2 - y.2) * (u.1 * v.2 - u.2 * v.1) = 0 := by
    linear_combination u.1 * h₂ - u.2 * h₁
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right det))
    (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right det))

private lemma mapped_pair_tiling {ι : Type*} [Fintype ι] (F : Lattice →+ Lattice)
    (hF : Function.Injective F) (p : ι × Fin 2 → Lattice) (hp : Function.Injective p)
    (a b v : Lattice) (hba : b - a = F v) (hstep : ∀ i, p (i, 1) = p (i, 0) + v)
    (A : Finset Lattice) (hA : univ.image p = A) :
    TilesByTranslation {a, b} (A.image F) := by
  rw [← hA, image_image]
  apply pair_tiling a b (F ∘ p) (hF.comp hp)
  intro i
  simp [hstep, hba]

private def latticePoint (L : ℕ) (i : Fin L × Fin L) : Lattice :=
  ((i.1.val : ℤ), (i.2.val : ℤ))

private lemma latticePoint_injective (L : ℕ) : Function.Injective (latticePoint L) := by
  intro i j h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change (i.1.val : ℤ) = (j.1.val : ℤ) at hx
  change (i.2.val : ℤ) = (j.2.val : ℤ) at hy
  exact Prod.ext (Fin.ext (by exact_mod_cast hx)) (Fin.ext (by exact_mod_cast hy))

private def square (L : ℕ) : Finset Lattice := univ.image (latticePoint L)

private def blocks (q d : ℕ) : Fin q × Fin 2 × Fin d ≃ Fin ((q * 2) * d) :=
  (Equiv.prodAssoc (Fin q) (Fin 2) (Fin d)).symm.trans
    ((finProdFinEquiv.prodCongr (Equiv.refl (Fin d))).trans finProdFinEquiv)

private def rowIndices (q d L : ℕ) :
    ((Fin q × Fin d × Fin L) × Fin 2) ≃ (Fin q × Fin 2 × Fin d) × Fin L where
  toFun p := ((p.1.1, p.2, p.1.2.1), p.1.2.2)
  invFun p := ((p.1.1, p.1.2.2, p.2), p.1.2.1)
  left_inv := by rintro ⟨⟨k, r, y⟩, t⟩; rfl
  right_inv := by rintro ⟨⟨k, t, r⟩, y⟩; rfl

private lemma square_tiling (F : Lattice →+ Lattice) (hF : Function.Injective F)
    (a b : Lattice) (q d L : ℕ) (hL : (q * 2) * d = L) (vertical : Bool)
    (hba : b - a = F (if vertical then (0, (d : ℤ)) else ((d : ℤ), 0))) :
    TilesByTranslation {a, b} ((square L).image F) := by
  let horizontal := (rowIndices q d L).trans
    (((blocks q d).trans (finCongr hL)).prodCongr (Equiv.refl (Fin L)))
  let indices := if vertical then horizontal.trans (Equiv.prodComm (Fin L) (Fin L)) else horizontal
  let p := latticePoint L ∘ indices
  refine mapped_pair_tiling F hF p ((latticePoint_injective L).comp indices.injective)
    a b _ hba ?_ (square L) (image_of_equiv indices (latticePoint L))
  rintro ⟨k, r, y⟩
  cases vertical <;> apply Prod.ext <;>
    simp [p, indices, horizontal, blocks, rowIndices, latticePoint, finProdFinEquiv_apply_val,
      Nat.cast_add, Nat.cast_mul] <;> ring

private def subsetPairs {n : ℕ} (i : Fin n) :
    ({s : Finset (Fin n) // i ∉ s} × Fin 2) ≃ Finset (Fin n) where
  toFun x := if x.2 = 0 then x.1.val else insert i x.1.val
  invFun s := (⟨s.erase i, notMem_erase _ _⟩, if i ∈ s then 1 else 0)
  left_inv := by
    rintro ⟨⟨s, hs⟩, d⟩
    fin_cases d <;> simp [hs]
  right_inv := by
    intro s
    by_cases hs : i ∈ s
    · simp [hs, insert_erase hs]
    · simp [hs]

private lemma subset_sum_tiling {n : ℕ} (a b : Fin n → Lattice)
    (hinj : Function.Injective (fun s : Finset (Fin n) ↦ ∑ j ∈ s, (b j - a j))) :
    ∃ B : Finset Lattice, B.Nonempty ∧ ∀ i, TilesByTranslation {a i, b i} B := by
  classical
  let sum : Finset (Fin n) → Lattice := fun s ↦ ∑ j ∈ s, (b j - a j)
  refine ⟨univ.image sum, ⟨0, mem_image.mpr ⟨∅, mem_univ _, by simp [sum]⟩⟩, fun i ↦ ?_⟩
  let _ : Fintype {s : Finset (Fin n) // i ∉ s} := Fintype.ofFinite _
  rw [← image_of_equiv (subsetPairs i) sum]
  refine pair_tiling (a i) (b i) (sum ∘ subsetPairs i) (hinj.comp (subsetPairs i).injective) ?_
  intro s
  simp [sum, subsetPairs, sum_insert s.property]
  abel

private def trianglePoint : Fin 16 → Lattice :=
  ![(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (2, 1), (2, 2),
    (2, 3), (2, 4), (3, 1), (3, 2), (3, 3), (3, 4), (4, 2), (4, 3)]

private def triangleBase : Fin 3 → Fin 8 → Lattice :=
  ![![(0, 0), (0, 1), (1, 2), (1, 3), (2, 1), (2, 4), (3, 2), (3, 3)],
    ![(0, 0), (1, 0), (1, 2), (2, 1), (2, 3), (3, 1), (3, 3), (4, 2)],
    ![(0, 0), (0, 1), (1, 0), (1, 3), (2, 2), (2, 3), (3, 1), (3, 2)]]

private def triangleDirection : Fin 3 → Lattice := ![(1, 0), (0, 1), (1, 1)]

private def trianglePairs (d : Fin 3) (p : Fin 8 × Fin 2) : Lattice :=
  if p.2 = 0 then triangleBase d p.1 else triangleBase d p.1 + triangleDirection d

private lemma triangle_injective (d : Fin 3) : Function.Injective (trianglePairs d) := by
  fin_cases d <;> decide

private lemma triangle_image (d : Fin 3) :
    univ.image (trianglePairs d) = univ.image trianglePoint := by
  fin_cases d <;> decide

private lemma triangle_tiling (F : Lattice →+ Lattice) (hF : Function.Injective F)
    (a b : Lattice) (d : Fin 3) (hba : b - a = F (triangleDirection d)) :
    TilesByTranslation {a, b} ((univ.image trianglePoint).image F) :=
  mapped_pair_tiling F hF (trianglePairs d) (triangle_injective d) a b _ hba
    (fun _ ↦ rfl) _ (triangle_image d)

theorem commonTiling : OMA.R_mo_425311_R1.H2 := by
  classical
  intro n D h
  dsimp only at h
  rcases h with ⟨u, v, det, directions⟩ | ⟨a, b, hD, hinj⟩ | ⟨u, v, det, directions⟩
  · choose a b d hd hD hab using directions
    let L := 2 * ∏ i, d i
    have hL : 0 < L := Nat.mul_pos (by decide) (prod_pos fun i _ ↦ hd i)
    have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
    refine ⟨(square L).image (linear u v), ?_, fun i ↦ ?_⟩
    · exact ((univ_nonempty : (univ : Finset (Fin L × Fin L)).Nonempty).image _).image _
    · obtain ⟨q, hq⟩ := dvd_prod_of_mem d (mem_univ i)
      have hlen : (q * 2) * d i = L := by dsimp [L]; rw [hq]; ring
      rw [hD i]
      rcases hab i with h | h
      · exact square_tiling _ (linear_injective det) _ _ q (d i) L hlen false h
      · exact square_tiling _ (linear_injective det) _ _ q (d i) L hlen true h
  · obtain ⟨B, hB, tiles⟩ := subset_sum_tiling a b hinj
    exact ⟨B, hB, fun i ↦ hD i ▸ tiles i⟩
  · refine ⟨(univ.image trianglePoint).image (linear u v), (univ_nonempty.image _).image _,
      fun i ↦ ?_⟩
    obtain ⟨a, b, d, hD, hab⟩ := directions i
    rw [hD]
    exact triangle_tiling _ (linear_injective det) a b d hab

end DominoTilings

theorem OMA.solution : OMA.R_mo_425311_R1.H2 := DominoTilings.commonTiling

