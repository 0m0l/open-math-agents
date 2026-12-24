import OMAStatements.S_mo_180600
import Mathlib
-- Credit: @pankajarm
namespace OMA.S_mo_180600.Sol

def cubeTbl : Fin 6 → Fin 4 → Fin 6 :=
  ![![2, 3, 4, 5], ![2, 5, 4, 3], ![0, 3, 1, 5], ![0, 4, 1, 2], ![0, 5, 1, 3], ![0, 2, 1, 4]]

def dodTbl : Fin 12 → Fin 5 → Fin 12 :=
  ![![1, 2, 3, 4, 5], ![0, 2, 7, 6, 5], ![0, 3, 8, 7, 1], ![0, 4, 9, 8, 2], ![0, 5, 10, 9, 3],
    ![0, 1, 6, 10, 4], ![11, 10, 5, 1, 7], ![11, 6, 1, 2, 8], ![11, 7, 2, 3, 9],
    ![11, 8, 3, 4, 10], ![11, 9, 4, 5, 6], ![6, 7, 8, 9, 10]]

def cubeAdj (u v : Fin 6) : Bool := decide (∃ k : Fin 4, cubeTbl u k = v)

def dodAdj (u v : Fin 12) : Bool := decide (∃ k : Fin 5, dodTbl u k = v)

def cubeMap : PlanarCubicMap where
  F := 6
  sides := fun _ => 4
  adj := cubeAdj
  nbr := cubeTbl
  sides_pos := by decide
  adj_symm := by unfold cubeAdj; decide
  adj_irrefl := by unfold cubeAdj; decide
  nbr_inj := by unfold cubeTbl; decide
  adj_iff := by intro u v; simp [cubeAdj]
  trivalent_cycle := by unfold cubeAdj; decide
  euler := by decide

def dodMap : PlanarCubicMap where
  F := 12
  sides := fun _ => 5
  adj := dodAdj
  nbr := dodTbl
  sides_pos := by decide
  adj_symm := by unfold dodAdj; decide
  adj_irrefl := by unfold dodAdj; decide
  nbr_inj := by unfold dodTbl; decide
  adj_iff := by intro u v; simp [dodAdj]
  trivalent_cycle := by unfold dodAdj; decide
  euler := by decide

end OMA.S_mo_180600.Sol
namespace OMA.S_mo_180600.Sol

theorem finSum_eq (n : Nat) (f : Fin n → Int) : finSum n f = ∑ i, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl

theorem finCount_eq (n : Nat) (p : Fin n → Bool) :
    finCount n p = ∑ i, if p i = true then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finCount, ih, Fin.sum_univ_castSucc]; rfl

theorem finCount_card (n : Nat) (p : Fin n → Bool) :
    finCount n p = (Finset.univ.filter (fun i => p i = true)).card := by
  rw [finCount_eq, Finset.card_filter]

theorem euler' (M : PlanarCubicMap) : ∑ f, ((6 : Int) - (M.sides f : Int)) = 12 := by
  rw [← finSum_eq]; exact M.euler

theorem part1 (M : PlanarCubicMap) : ∃ f : Fin M.F, M.sides f ≤ 5 := by
  by_contra h
  push Not at h
  have h1 : ∑ f, ((6 : Int) - (M.sides f : Int)) ≤ ∑ f : Fin M.F, (0 : Int) :=
    Finset.sum_le_sum (fun f _ => by have := h f; omega)
  rw [euler'] at h1
  simp at h1

theorem part2 (M : PlanarCubicMap) (hM : noSmallFaces M) : 12 ≤ finCount M.F (isPentagon M) := by
  have h1 : ∑ f, ((6 : Int) - (M.sides f : Int)) ≤
      ∑ f, (if isPentagon M f = true then (1 : Int) else 0) := by
    refine Finset.sum_le_sum (fun f _ => ?_)
    have := hM f
    by_cases h5 : M.sides f = 5
    · have : isPentagon M f = true := by simp [isPentagon, h5]
      rw [if_pos this]; omega
    · have : isPentagon M f = false := by simp [isPentagon, h5]
      rw [if_neg (by simp [this])]; omega
  rw [euler'] at h1
  have h2 : ((finCount M.F (isPentagon M) : Nat) : Int) =
      ∑ f, (if isPentagon M f = true then (1 : Int) else 0) := by
    rw [finCount_eq]; push_cast; rfl
  omega

theorem pent_iff (M : PlanarCubicMap) (f : Fin M.F) : isPentagon M f = true ↔ M.sides f = 5 := by
  simp [isPentagon]

theorem rot_inj (s : Nat) (a b : Nat) (ha : a < s) (hb : b < s) (h : (a + 1) % s = (b + 1) % s) :
    a = b := by
  have e : ∀ x, x < s → (x + 1) % s = if x + 1 = s then 0 else x + 1 := by
    intro x hx
    split_ifs with h'
    · rw [h', Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [e a ha, e b hb] at h
  split_ifs at h <;> omega

theorem part3 (M : PlanarCubicMap)
    (hno : ∀ u v : Fin M.F, M.adj u v = true → M.sides u = 5 → M.sides v ≠ 5)
    (f : Fin M.F) : 2 * pentNeighbors M f ≤ M.sides f := by
  unfold pentNeighbors
  rw [finCount_card]
  set s := M.sides f
  set T := Finset.univ.filter (fun k : Fin s => isPentagon M (M.nbr f k) = true)
  let g : Fin s → Fin s := fun k => ⟨(k.val + 1) % s, Nat.mod_lt _ (M.sides_pos f)⟩
  have ginj : Function.Injective g := by
    intro a b h
    have := congrArg Fin.val h
    exact Fin.ext (rot_inj s a b a.isLt b.isLt this)
  have hdisj : Disjoint T (T.image g) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk'
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, pent_iff] at hk hj
    exact hno _ _ (M.trivalent_cycle f j) hj hk
  have hc := Finset.card_union_of_disjoint hdisj
  rw [Finset.card_image_of_injective _ ginj] at hc
  have : (T ∪ T.image g).card ≤ s := by
    calc (T ∪ T.image g).card ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_le_univ _
      _ = s := Finset.card_fin s
  omega

theorem inner_sum (M : PlanarCubicMap) (f : Fin M.F) (g : Fin M.F → Int) :
    ∑ k, g (M.nbr f k) = ∑ v, if M.adj f v = true then g v else 0 := by
  rw [← Finset.sum_filter]
  have himg : Finset.univ.filter (fun v => M.adj f v = true) = Finset.univ.image (M.nbr f) := by
    ext v
    simp [M.adj_iff]
  rw [himg, Finset.sum_image (fun a _ b _ h => M.nbr_inj f a b h)]

theorem card_adj (M : PlanarCubicMap) (v : Fin M.F) :
    (Finset.univ.filter (fun f => M.adj v f = true)).card = M.sides v := by
  have himg : Finset.univ.filter (fun f => M.adj v f = true) = Finset.univ.image (M.nbr v) := by
    ext w
    simp [M.adj_iff]
  rw [himg, Finset.card_image_of_injective _ (fun a b h => M.nbr_inj v a b h)]
  simp

theorem double_count (M : PlanarCubicMap) (g : Fin M.F → Int) :
    ∑ f, ∑ k, g (M.nbr f k) = ∑ v, g v * (M.sides v : Int) := by
  simp_rw [inner_sum M]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [← card_adj M v, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [M.adj_symm f v]
  split_ifs <;> simp

theorem pentNeighbors_eq (M : PlanarCubicMap) (f : Fin M.F) :
    (pentNeighbors M f : Int) = ∑ k, (if isPentagon M (M.nbr f k) = true then (1 : Int) else 0) := by
  unfold pentNeighbors
  rw [finCount_eq]; push_cast; rfl

theorem part4 (M : PlanarCubicMap) (hM : noSmallFaces M) :
    ∃ u v : Fin M.F, M.adj u v = true ∧ M.sides u = 5 ∧ M.sides v ≤ 6 := by
  by_contra hcon
  push Not at hcon
  have hno : ∀ u v : Fin M.F, M.adj u v = true → M.sides u = 5 → M.sides v ≠ 5 := by
    intro u v h1 h2; have := hcon u v h1 h2; omega
  have hpos : ∀ f, 0 < pentNeighbors M f → 7 ≤ M.sides f := by
    intro f hf
    unfold pentNeighbors at hf
    rw [finCount_card, Finset.card_pos] at hf
    obtain ⟨k, hk⟩ := hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pent_iff] at hk
    have hadj : M.adj f (M.nbr f k) = true := (M.adj_iff _ _).2 ⟨k, rfl⟩
    rw [M.adj_symm] at hadj
    have := hcon _ _ hadj hk
    omega
  let P : Fin M.F → Int := fun f => if isPentagon M f = true then 1 else 0
  have hdc : ∑ f, (pentNeighbors M f : Int) = ∑ v, P v * (M.sides v : Int) := by
    simp_rw [pentNeighbors_eq]
    exact double_count M P
  have hterm : ∀ f, 10 * ((6 : Int) - M.sides f) - 2 * (P f * M.sides f) +
      2 * (pentNeighbors M f : Int) ≤ 0 := by
    intro f
    have h5 := hM f
    have h3 := part3 M hno f
    by_cases hp : M.sides f = 5
    · have : P f = 1 := by simp [P, isPentagon, hp]
      rw [this, hp]
      have : pentNeighbors M f = 0 := by
        by_contra hne; have := hpos f (Nat.pos_of_ne_zero hne); omega
      rw [this]; norm_num
    · have : P f = 0 := by simp [P, isPentagon, hp]
      rw [this]
      by_cases h6 : M.sides f = 6
      · have : pentNeighbors M f = 0 := by
          by_contra hne; have := hpos f (Nat.pos_of_ne_zero hne); omega
        rw [this, h6]; norm_num
      · omega
  have hsum := Finset.sum_le_sum (fun f (_ : f ∈ Finset.univ) => hterm f)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, euler', hdc] at hsum
  simp at hsum

end OMA.S_mo_180600.Sol

open OMA.S_mo_180600 OMA.S_mo_180600.Sol in
theorem OMA.solution : type_of% @OMA.S_mo_180600.main := by
  refine ⟨part1, part2, fun M h f _ => part3 M h f, part4, ⟨cubeMap, rfl, fun _ => rfl⟩,
    ⟨dodMap, rfl, fun _ => (by decide : 5 ≤ 5), by decide, ?_⟩⟩
  intro u v _ h
  exact absurd h.2 (by simp [dodMap])
