import OMAStatements.S_mo_360904
import Mathlib

open OMA.S_mo_360904

namespace OMA.P_mo_360904

structure H3 where
  x : ℤ
  y : ℤ
  z : ℤ

instance : Mul H3 := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩⟩
instance : One H3 := ⟨⟨0, 0, 0⟩⟩
instance : Inv H3 := ⟨fun a => ⟨-a.x, -a.y, -a.z + a.x * a.y⟩⟩

theorem H3.eq' {a b : H3} (h1 : a.x = b.x) (h2 : a.y = b.y) (h3 : a.z = b.z) : a = b := by
  cases a; cases b; simp_all

@[simp] theorem H3.mul_x' (a b : H3) : (a * b).x = a.x + b.x := rfl
@[simp] theorem H3.mul_y' (a b : H3) : (a * b).y = a.y + b.y := rfl
@[simp] theorem H3.mul_z' (a b : H3) : (a * b).z = a.z + b.z + a.x * b.y := rfl
@[simp] theorem H3.one_x' : (1 : H3).x = 0 := rfl
@[simp] theorem H3.one_y' : (1 : H3).y = 0 := rfl
@[simp] theorem H3.one_z' : (1 : H3).z = 0 := rfl
@[simp] theorem H3.inv_x' (a : H3) : (a⁻¹).x = -a.x := rfl
@[simp] theorem H3.inv_y' (a : H3) : (a⁻¹).y = -a.y := rfl
@[simp] theorem H3.inv_z' (a : H3) : (a⁻¹).z = -a.z + a.x * a.y := rfl

instance : Group H3 := Group.ofLeftAxioms
  (fun a b c => H3.eq' (by simp <;> ring) (by simp <;> ring) (by simp <;> ring))
  (fun a => H3.eq' (by simp) (by simp) (by simp))
  (fun a => H3.eq' (by simp) (by simp) (by simp <;> ring))

theorem H3.comm_eq (h k : H3) : h * k * h⁻¹ * k⁻¹ = ⟨0, 0, h.x * k.y - k.x * h.y⟩ :=
  H3.eq' (by simp) (by simp) (by simp <;> ring)

theorem H3.prod_central (n : ℕ) (c : Fin n → ℤ) :
    (List.ofFn fun j => (⟨0, 0, c j⟩ : H3)).prod = ⟨0, 0, ∑ j, c j⟩ := by
  induction n with
  | zero => exact H3.eq' (by simp) (by simp) (by simp)
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun j => c j.succ), Fin.sum_univ_succ]
    exact H3.eq' (by simp) (by simp) (by simp)

@[simp] theorem abVec_mul' (g p : ℕ) (u v : SurfacePi1 g p) :
    abVec g p (u * v) = abVec g p u + abVec g p v := by simp [abVec]
@[simp] theorem abVec_inv' (g p : ℕ) (u : SurfacePi1 g p) :
    abVec g p u⁻¹ = -abVec g p u := by simp [abVec]
@[simp] theorem abVec_one' (g p : ℕ) : abVec g p 1 = 0 := by simp [abVec]
@[simp] theorem abVec_of' (g p : ℕ) (c : SurfaceGen g p) :
    abVec g p (FreeGroup.of c) = fun t => if t = c then 1 else 0 := by simp [abVec, abHom]


def ev (g : ℕ) (r s : SurfaceGen g 0) : SurfaceGen g 0 → H3 :=
  fun c => ⟨if r = c then 1 else 0, if s = c then 1 else 0, 0⟩

theorem ev_x (g : ℕ) (r s : SurfaceGen g 0) (u : SurfacePi1 g 0) :
    (FreeGroup.lift (ev g r s) u).x = abVec g 0 u r := by
  induction u using FreeGroup.induction_on with
  | C1 => simp
  | of c => simp [ev]
  | inv_of c _ => simp [ev]
  | mul u v hu hv => simp [hu, hv]

theorem ev_y (g : ℕ) (r s : SurfaceGen g 0) (u : SurfacePi1 g 0) :
    (FreeGroup.lift (ev g r s) u).y = abVec g 0 u s := by
  induction u using FreeGroup.induction_on with
  | C1 => simp
  | of c => simp [ev]
  | inv_of c _ => simp [ev]
  | mul u v hu hv => simp [hu, hv]

def fM (g : ℕ) (φ : SurfacePi1 g 0 →* SurfacePi1 g 0) (r s : SurfaceGen g 0) :
    SurfaceGen g 0 → H3 :=
  fun c => ⟨abVec g 0 (φ (FreeGroup.of c)) r, abVec g 0 (φ (FreeGroup.of c)) s, 0⟩

def DM (g : ℕ) (φ : SurfacePi1 g 0 →* SurfacePi1 g 0) (r s : SurfaceGen g 0) :
    SurfacePi1 g 0 →* Multiplicative ℤ :=
  FreeGroup.lift fun c => Multiplicative.ofAdd (FreeGroup.lift (ev g r s) (φ (FreeGroup.of c))).z

theorem key (g : ℕ) (φ : SurfacePi1 g 0 →* SurfacePi1 g 0) (r s : SurfaceGen g 0)
    (u : SurfacePi1 g 0) :
    (FreeGroup.lift (fM g φ r s) u).x = (FreeGroup.lift (ev g r s) (φ u)).x ∧
    (FreeGroup.lift (fM g φ r s) u).y = (FreeGroup.lift (ev g r s) (φ u)).y ∧
    (FreeGroup.lift (ev g r s) (φ u)).z =
      (FreeGroup.lift (fM g φ r s) u).z + Multiplicative.toAdd (DM g φ r s u) := by
  induction u using FreeGroup.induction_on with
  | C1 => simp
  | of c =>
    refine ⟨?_, ?_, ?_⟩
    · simp [fM, ev_x]
    · simp [fM, ev_y]
    · simp [fM, DM]
  | inv_of c ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · simp only [map_inv, H3.inv_x']; rw [h1]
    · simp only [map_inv, H3.inv_y']; rw [h2]
    · simp only [map_inv, H3.inv_z', H3.inv_x', H3.inv_y', toAdd_inv]
      rw [h3, h1, h2]; ring
  | mul u v hu hv =>
    obtain ⟨h1, h2, h3⟩ := hu
    obtain ⟨k1, k2, k3⟩ := hv
    refine ⟨?_, ?_, ?_⟩
    · simp only [map_mul, H3.mul_x']; rw [h1, k1]
    · simp only [map_mul, H3.mul_y']; rw [h2, k2]
    · simp only [map_mul, H3.mul_z', toAdd_mul]
      rw [h3, k3, h1, k2]; ring

theorem lift_bdry (g : ℕ) (f : SurfaceGen g 0 → H3) :
    FreeGroup.lift f (boundaryElem g 0) =
      ⟨0, 0, ∑ j : Fin g, ((f (.a j)).x * (f (.b j)).y - (f (.b j)).x * (f (.a j)).y)⟩ := by
  have hp : puncturePart g 0 = 1 := by simp [puncturePart]
  rw [boundaryElem, hp, mul_one, genusPart, map_list_prod, List.map_ofFn]
  have : (FreeGroup.lift f) ∘ (fun j => comm (genA g 0 j) (genB g 0 j)) =
      fun j => (⟨0, 0, (f (.a j)).x * (f (.b j)).y - (f (.b j)).x * (f (.a j)).y⟩ : H3) := by
    funext j
    simp only [Function.comp, OMA.S_mo_360904.comm, map_mul, map_inv, genA, genB, FreeGroup.lift_apply_of]
    exact H3.comm_eq _ _
  rw [this, H3.prod_central]

theorem hom_bdry_one (g : ℕ) (D : SurfacePi1 g 0 →* Multiplicative ℤ) :
    D (boundaryElem g 0) = 1 := by
  have hp : puncturePart g 0 = 1 := by simp [puncturePart]
  have hc : ∀ j, D (comm (genA g 0 j) (genB g 0 j)) = 1 := by
    intro j
    simp only [OMA.S_mo_360904.comm, map_mul, map_inv]
    rw [mul_right_comm (D _) (D _), mul_inv_cancel, one_mul, mul_inv_cancel]
  rw [boundaryElem, hp, mul_one, genusPart, map_list_prod, List.map_ofFn]
  simp [Function.comp_def, hc]

theorem bdry_ev (g : ℕ) (r s : Fin g ⊕ Fin g) :
    (FreeGroup.lift (ev g (genusIdxToGen g r) (genusIdxToGen g s)) (boundaryElem g 0)).z =
      sympJ g r s := by
  rw [lift_bdry]
  cases r <;> cases s <;> simp [ev, genusIdxToGen, sympJ] <;> split_ifs <;> simp

theorem ev_bdry_inv (g : ℕ) (r s : Fin g ⊕ Fin g) :
    (FreeGroup.lift (ev g (genusIdxToGen g r) (genusIdxToGen g s)) (boundaryElem g 0)⁻¹).z =
      - sympJ g r s := by
  rw [← bdry_ev g r s, map_inv, lift_bdry]
  simp

theorem sympl_key (g : ℕ) (φ : MulAut (SurfacePi1 g 0)) (r s : Fin g ⊕ Fin g) :
    ∑ j : Fin g, (abMatrix g φ r (.inl j) * abMatrix g φ s (.inr j) -
      abMatrix g φ r (.inr j) * abMatrix g φ s (.inl j)) =
    (FreeGroup.lift (ev g (genusIdxToGen g r) (genusIdxToGen g s)) (φ (boundaryElem g 0))).z := by
  have h := (key g φ.toMonoidHom (genusIdxToGen g r) (genusIdxToGen g s) (boundaryElem g 0)).2.2
  rw [hom_bdry_one, toAdd_one, add_zero, lift_bdry] at h
  exact h.symm




theorem ip_mul {g p : ℕ} {φ ψ : MulAut (SurfacePi1 g p)} {σ τ : Equiv.Perm (Fin p)}
    (h1 : InducesPerm g p φ σ) (h2 : InducesPerm g p ψ τ) : InducesPerm g p (φ * ψ) (σ * τ) := by
  intro i
  obtain ⟨w, hw⟩ := h2 i
  obtain ⟨v, hv⟩ := h1 (τ i)
  refine ⟨φ w * v, ?_⟩
  rw [MulAut.mul_apply, hw, map_mul, map_mul, map_inv, hv, Equiv.Perm.mul_apply]
  group

theorem ip_inv {g p : ℕ} {φ : MulAut (SurfacePi1 g p)} {σ : Equiv.Perm (Fin p)}
    (h : InducesPerm g p φ σ) : InducesPerm g p φ⁻¹ σ⁻¹ := by
  intro j
  obtain ⟨w, hw⟩ := h (σ⁻¹ j)
  rw [show σ (σ⁻¹ j) = j by simp] at hw
  refine ⟨(φ⁻¹ w)⁻¹, ?_⟩
  have hx : genX g p j = w⁻¹ * φ (genX g p (σ⁻¹ j)) * w := by rw [hw]; group
  rw [hx, map_mul, map_mul, map_inv, MulAut.inv_apply_self, inv_inv]

theorem ip_one (g p : ℕ) : InducesPerm g p 1 1 := fun i => ⟨1, by simp⟩

theorem ip_unique {g p : ℕ} {φ : MulAut (SurfacePi1 g p)} {σ τ : Equiv.Perm (Fin p)}
    (h1 : InducesPerm g p φ σ) (h2 : InducesPerm g p φ τ) : σ = τ := by
  refine Equiv.ext fun i => ?_
  obtain ⟨w, hw⟩ := h1 i
  obtain ⟨v, hv⟩ := h2 i
  have := congrArg (fun u => abVec g p u (.x (σ i))) (hw.symm.trans hv)
  by_contra hne
  have hne' := Ne.symm hne
  simp [genX, hne, hne'] at this

theorem bf_one (g p : ℕ) : IsBdryFixing g p 1 := by unfold IsBdryFixing; rfl

theorem bf_mul {g p : ℕ} {φ ψ : MulAut (SurfacePi1 g p)} (h1 : IsBdryFixing g p φ)
    (h2 : IsBdryFixing g p ψ) : IsBdryFixing g p (φ * ψ) := by
  unfold IsBdryFixing at *; rw [MulAut.mul_apply, h2, h1]

theorem bf_inv {g p : ℕ} {φ : MulAut (SurfacePi1 g p)} (h : IsBdryFixing g p φ) :
    IsBdryFixing g p φ⁻¹ := by
  unfold IsBdryFixing at *
  calc φ⁻¹ (boundaryElem g p) = φ⁻¹ (φ (boundaryElem g p)) := by rw [h]
    _ = boundaryElem g p := by rw [MulAut.inv_apply_self]

theorem mod_mul {g p : ℕ} {φ ψ : MulAut (SurfacePi1 g p)} (h1 : φ ∈ ModImageCarrier g p)
    (h2 : ψ ∈ ModImageCarrier g p) : φ * ψ ∈ ModImageCarrier g p := by
  obtain ⟨b1, σ, hσ⟩ := h1
  obtain ⟨b2, τ, hτ⟩ := h2
  exact ⟨bf_mul b1 b2, σ * τ, ip_mul hσ hτ⟩

theorem mod_inv {g p : ℕ} {φ : MulAut (SurfacePi1 g p)} (h : φ ∈ ModImageCarrier g p) :
    φ⁻¹ ∈ ModImageCarrier g p := by
  obtain ⟨b, σ, hσ⟩ := h
  exact ⟨bf_inv b, σ⁻¹, ip_inv hσ⟩

theorem genus_fix {g p : ℕ} {F : Type*} [FunLike F (SurfacePi1 g p) (SurfacePi1 g p)]
    [MonoidHomClass F (SurfacePi1 g p) (SurfacePi1 g p)] (f : F)
    (h : ∀ j, f (comm (genA g p j) (genB g p j)) = comm (genA g p j) (genB g p j)) :
    f (genusPart g p) = genusPart g p := by
  simp only [genusPart, map_list_prod, List.map_ofFn, Function.comp_def, h]

theorem punct_fix_all {g p : ℕ} {F : Type*} [FunLike F (SurfacePi1 g p) (SurfacePi1 g p)]
    [MonoidHomClass F (SurfacePi1 g p) (SurfacePi1 g p)] (f : F)
    (h : ∀ i, f (genX g p i) = genX g p i) :
    f (puncturePart g p) = puncturePart g p := by
  simp only [puncturePart, map_list_prod, List.map_ofFn, Function.comp_def, h]

def xx (g p i : ℕ) : SurfacePi1 g p := if h : i < p then genX g p ⟨i, h⟩ else 1

def Q (g p n : ℕ) : SurfacePi1 g p := (List.ofFn fun i : Fin n => xx g p i.val).prod

theorem Q_succ (g p n : ℕ) : Q g p (n + 1) = Q g p n * xx g p n := by
  rw [Q, List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]; rfl

theorem Q_p (g p : ℕ) : puncturePart g p = Q g p p := by
  unfold puncturePart Q
  congr 1
  apply congrArg List.ofFn
  funext i
  simp [xx]

theorem punct_fix_braid {g p : ℕ} (F : SurfacePi1 g p →* SurfacePi1 g p) (k : ℕ) (hk : k + 1 < p)
    (ho : ∀ i (hi : i < p), i ≠ k → i ≠ k + 1 → F (genX g p ⟨i, hi⟩) = genX g p ⟨i, hi⟩)
    (hkk : F (genX g p ⟨k, Nat.lt_of_succ_lt hk⟩) * F (genX g p ⟨k + 1, hk⟩) =
      genX g p ⟨k, Nat.lt_of_succ_lt hk⟩ * genX g p ⟨k + 1, hk⟩) :
    F (puncturePart g p) = puncturePart g p := by
  have hxx : ∀ i, i ≠ k → i ≠ k + 1 → F (xx g p i) = xx g p i := by
    intro i h1 h2
    unfold xx
    split_ifs with h
    · exact ho i h h1 h2
    · exact map_one F
  have low : ∀ n, n ≤ k → F (Q g p n) = Q g p n := by
    intro n
    induction n with
    | zero => intro _; simp [Q]
    | succ n ih => intro hn; rw [Q_succ, map_mul, ih (by omega), hxx n (by omega) (by omega)]
  have base : F (Q g p (k + 1 + 1)) = Q g p (k + 1 + 1) := by
    rw [Q_succ, Q_succ, map_mul, map_mul, low k le_rfl, mul_assoc, mul_assoc]
    have e1 : xx g p k = genX g p ⟨k, Nat.lt_of_succ_lt hk⟩ := dif_pos (Nat.lt_of_succ_lt hk)
    have e2 : xx g p (k + 1) = genX g p ⟨k + 1, hk⟩ := dif_pos hk
    rw [e1, e2, hkk]
  have high : ∀ n, k + 1 + 1 ≤ n → F (Q g p n) = Q g p n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact base
    | succ n hn ih => rw [Q_succ, map_mul, ih, hxx n (by omega) (by omega)]
  rw [Q_p]; exact high p (by omega)


theorem fwd_k (g p k : ℕ) (hk : k + 1 < p) :
    artinBraidFwd g p k hk (genX g p ⟨k, Nat.lt_of_succ_lt hk⟩) =
      genX g p ⟨k, Nat.lt_of_succ_lt hk⟩ * genX g p ⟨k + 1, hk⟩ *
        (genX g p ⟨k, Nat.lt_of_succ_lt hk⟩)⁻¹ := by
  simp [artinBraidFwd, genX]

theorem fwd_k1 (g p k : ℕ) (hk : k + 1 < p) :
    artinBraidFwd g p k hk (genX g p ⟨k + 1, hk⟩) = genX g p ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  simp [artinBraidFwd, genX]

theorem fwd_o (g p k : ℕ) (hk : k + 1 < p) (i : ℕ) (hi : i < p) (h1 : i ≠ k) (h2 : i ≠ k + 1) :
    artinBraidFwd g p k hk (genX g p ⟨i, hi⟩) = genX g p ⟨i, hi⟩ := by
  simp [artinBraidFwd, genX, h1, h2]

theorem fwd_a (g p k : ℕ) (hk : k + 1 < p) (j : Fin g) :
    artinBraidFwd g p k hk (genA g p j) = genA g p j := by simp [artinBraidFwd, genA]

theorem fwd_b (g p k : ℕ) (hk : k + 1 < p) (j : Fin g) :
    artinBraidFwd g p k hk (genB g p j) = genB g p j := by simp [artinBraidFwd, genB]

theorem inv_k (g p k : ℕ) (hk : k + 1 < p) :
    artinBraidInv g p k hk (genX g p ⟨k, Nat.lt_of_succ_lt hk⟩) = genX g p ⟨k + 1, hk⟩ := by
  simp [artinBraidInv, genX]

theorem inv_k1 (g p k : ℕ) (hk : k + 1 < p) :
    artinBraidInv g p k hk (genX g p ⟨k + 1, hk⟩) =
      (genX g p ⟨k + 1, hk⟩)⁻¹ * genX g p ⟨k, Nat.lt_of_succ_lt hk⟩ * genX g p ⟨k + 1, hk⟩ := by
  simp [artinBraidInv, genX]

theorem inv_o (g p k : ℕ) (hk : k + 1 < p) (i : ℕ) (hi : i < p) (h1 : i ≠ k) (h2 : i ≠ k + 1) :
    artinBraidInv g p k hk (genX g p ⟨i, hi⟩) = genX g p ⟨i, hi⟩ := by
  simp [artinBraidInv, genX, h1, h2]

theorem inv_a (g p k : ℕ) (hk : k + 1 < p) (j : Fin g) :
    artinBraidInv g p k hk (genA g p j) = genA g p j := by simp [artinBraidInv, genA]

theorem inv_b (g p k : ℕ) (hk : k + 1 < p) (j : Fin g) :
    artinBraidInv g p k hk (genB g p j) = genB g p j := by simp [artinBraidInv, genB]

theorem braid_left (g p k : ℕ) (hk : k + 1 < p) :
    (artinBraidInv g p k hk).comp (artinBraidFwd g p k hk) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  rintro (j | j | ⟨i, hi⟩)
  · show artinBraidInv g p k hk (artinBraidFwd g p k hk (genA g p j)) = genA g p j
    rw [fwd_a, inv_a]
  · show artinBraidInv g p k hk (artinBraidFwd g p k hk (genB g p j)) = genB g p j
    rw [fwd_b, inv_b]
  · show artinBraidInv g p k hk (artinBraidFwd g p k hk (genX g p ⟨i, hi⟩)) = genX g p ⟨i, hi⟩
    rcases (show i = k ∨ i = k + 1 ∨ (i ≠ k ∧ i ≠ k + 1) by omega) with rfl | rfl | ⟨h1, h2⟩
    · rw [fwd_k, map_mul, map_mul, map_inv, inv_k, inv_k1]; group
    · rw [fwd_k1, inv_k]
    · rw [fwd_o g p k hk i hi h1 h2, inv_o g p k hk i hi h1 h2]

theorem braid_right (g p k : ℕ) (hk : k + 1 < p) :
    (artinBraidFwd g p k hk).comp (artinBraidInv g p k hk) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  rintro (j | j | ⟨i, hi⟩)
  · show artinBraidFwd g p k hk (artinBraidInv g p k hk (genA g p j)) = genA g p j
    rw [inv_a, fwd_a]
  · show artinBraidFwd g p k hk (artinBraidInv g p k hk (genB g p j)) = genB g p j
    rw [inv_b, fwd_b]
  · show artinBraidFwd g p k hk (artinBraidInv g p k hk (genX g p ⟨i, hi⟩)) = genX g p ⟨i, hi⟩
    rcases (show i = k ∨ i = k + 1 ∨ (i ≠ k ∧ i ≠ k + 1) by omega) with rfl | rfl | ⟨h1, h2⟩
    · rw [inv_k, fwd_k1]
    · rw [inv_k1, map_mul, map_mul, map_inv, fwd_k, fwd_k1]; group
    · rw [inv_o g p k hk i hi h1 h2, fwd_o g p k hk i hi h1 h2]

def braidAut (g p k : ℕ) (hk : k + 1 < p) : MulAut (SurfacePi1 g p) :=
  MonoidHom.toMulEquiv (artinBraidFwd g p k hk) (artinBraidInv g p k hk)
    (braid_left g p k hk) (braid_right g p k hk)

theorem braid (g p k : ℕ) (hk : k + 1 < p) :
    ∃ σk : MulAut (SurfacePi1 g p),
      (∀ w, σk w = artinBraidFwd g p k hk w) ∧
      (∀ w, σk⁻¹ w = artinBraidInv g p k hk w) ∧
      σk ∈ ModImageCarrier g p ∧
      InducesPerm g p σk (Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩) ∧
      σk * σk ∈ PModImageCarrier g p := by
  have hbf : IsBdryFixing g p (braidAut g p k hk) := by
    show artinBraidFwd g p k hk (boundaryElem g p) = boundaryElem g p
    rw [boundaryElem, map_mul, genus_fix (artinBraidFwd g p k hk) (fun j => by
      simp only [OMA.S_mo_360904.comm, map_mul, map_inv, fwd_a, fwd_b])]
    rw [punct_fix_braid (artinBraidFwd g p k hk) k hk (fun i hi h1 h2 => fwd_o g p k hk i hi h1 h2)
      (by rw [fwd_k, fwd_k1]; group)]
  have hip : InducesPerm g p (braidAut g p k hk)
      (Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩) := by
    rintro ⟨i, hi⟩
    show ∃ w, artinBraidFwd g p k hk (genX g p ⟨i, hi⟩) = w * genX g p
      (Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ ⟨i, hi⟩) * w⁻¹
    rcases (show i = k ∨ i = k + 1 ∨ (i ≠ k ∧ i ≠ k + 1) by omega) with rfl | rfl | ⟨h1, h2⟩
    · exact ⟨genX g p ⟨i, Nat.lt_of_succ_lt hk⟩, by rw [fwd_k, Equiv.swap_apply_left]⟩
    · exact ⟨1, by rw [fwd_k1, Equiv.swap_apply_right]; group⟩
    · refine ⟨1, ?_⟩
      rw [fwd_o g p k hk i hi h1 h2, Equiv.swap_apply_of_ne_of_ne]
      · group
      · simp [Fin.ext_iff, h1]
      · simp [Fin.ext_iff, h2]
  refine ⟨braidAut g p k hk, fun w => rfl, fun w => rfl, ⟨hbf, _, hip⟩, hip, ⟨bf_mul hbf hbf, ?_⟩⟩
  have := ip_mul hip hip
  rwa [Equiv.swap_mul_self] at this

theorem braid_comm (g p k l : ℕ) (hk : k + 1 < p) (hl : l + 1 < p) (h : k + 2 ≤ l) :
    (artinBraidFwd g p k hk).comp (artinBraidFwd g p l hl) =
      (artinBraidFwd g p l hl).comp (artinBraidFwd g p k hk) := by
  apply FreeGroup.ext_hom
  rintro (j | j | ⟨i, hi⟩)
  · show artinBraidFwd g p k hk (artinBraidFwd g p l hl (genA g p j)) =
      artinBraidFwd g p l hl (artinBraidFwd g p k hk (genA g p j))
    simp only [fwd_a]
  · show artinBraidFwd g p k hk (artinBraidFwd g p l hl (genB g p j)) =
      artinBraidFwd g p l hl (artinBraidFwd g p k hk (genB g p j))
    simp only [fwd_b]
  · show artinBraidFwd g p k hk (artinBraidFwd g p l hl (genX g p ⟨i, hi⟩)) =
      artinBraidFwd g p l hl (artinBraidFwd g p k hk (genX g p ⟨i, hi⟩))
    rcases (show i = k ∨ i = k + 1 ∨ i = l ∨ i = l + 1 ∨
      (i ≠ k ∧ i ≠ k + 1 ∧ i ≠ l ∧ i ≠ l + 1) by omega) with rfl | rfl | rfl | rfl | ⟨h1, h2, h3, h4⟩
    all_goals (simp (disch := omega) only [fwd_k, fwd_k1, fwd_o, map_mul, map_inv]) <;> group

theorem braid_rel (g p k : ℕ) (hk2 : k + 2 < p) :
    ((artinBraidFwd g p k (Nat.lt_of_succ_lt hk2)).comp
      (artinBraidFwd g p (k + 1) hk2)).comp
        (artinBraidFwd g p k (Nat.lt_of_succ_lt hk2)) =
    ((artinBraidFwd g p (k + 1) hk2).comp
      (artinBraidFwd g p k (Nat.lt_of_succ_lt hk2))).comp
        (artinBraidFwd g p (k + 1) hk2) := by
  apply FreeGroup.ext_hom
  rintro (j | j | ⟨i, hi⟩)
  · show artinBraidFwd g p k (Nat.lt_of_succ_lt hk2) (artinBraidFwd g p (k + 1) hk2
        (artinBraidFwd g p k (Nat.lt_of_succ_lt hk2) (genA g p j))) =
      artinBraidFwd g p (k + 1) hk2 (artinBraidFwd g p k (Nat.lt_of_succ_lt hk2)
        (artinBraidFwd g p (k + 1) hk2 (genA g p j)))
    simp only [fwd_a]
  · show artinBraidFwd g p k (Nat.lt_of_succ_lt hk2) (artinBraidFwd g p (k + 1) hk2
        (artinBraidFwd g p k (Nat.lt_of_succ_lt hk2) (genB g p j))) =
      artinBraidFwd g p (k + 1) hk2 (artinBraidFwd g p k (Nat.lt_of_succ_lt hk2)
        (artinBraidFwd g p (k + 1) hk2 (genB g p j)))
    simp only [fwd_b]
  · show artinBraidFwd g p k (Nat.lt_of_succ_lt hk2) (artinBraidFwd g p (k + 1) hk2
        (artinBraidFwd g p k (Nat.lt_of_succ_lt hk2) (genX g p ⟨i, hi⟩))) =
      artinBraidFwd g p (k + 1) hk2 (artinBraidFwd g p k (Nat.lt_of_succ_lt hk2)
        (artinBraidFwd g p (k + 1) hk2 (genX g p ⟨i, hi⟩)))
    rcases (show i = k ∨ i = k + 1 ∨ i = k + 1 + 1 ∨
      (i ≠ k ∧ i ≠ k + 1 ∧ i ≠ k + 1 + 1) by omega) with rfl | rfl | rfl | ⟨h1, h2, h3⟩
    all_goals (simp (disch := omega) only [fwd_k, fwd_k1, fwd_o, map_mul, map_inv]) <;> group


theorem pmod_of_fix {g p : ℕ} (φ : MulAut (SurfacePi1 g p))
    (hg : ∀ j, φ (comm (genA g p j) (genB g p j)) = comm (genA g p j) (genB g p j))
    (hx : ∀ i, φ (genX g p i) = genX g p i) : φ ∈ PModImageCarrier g p := by
  refine ⟨?_, fun i => ⟨1, by simp [hx]⟩⟩
  unfold IsBdryFixing
  rw [boundaryElem, map_mul, genus_fix φ hg, punct_fix_all φ hx]

def twAInv (g p : ℕ) (j₀ : Fin g) : SurfacePi1 g p →* SurfacePi1 g p :=
  FreeGroup.lift fun s =>
    match s with
    | .a j => genA g p j
    | .b j => if j = j₀ then genB g p j * (genA g p j)⁻¹ else genB g p j
    | .x i => genX g p i

def twBInv (g p : ℕ) (j₀ : Fin g) : SurfacePi1 g p →* SurfacePi1 g p :=
  FreeGroup.lift fun s =>
    match s with
    | .a j => if j = j₀ then genA g p j * (genB g p j)⁻¹ else genA g p j
    | .b j => genB g p j
    | .x i => genX g p i

theorem twistA (g p : ℕ) (j₀ : Fin g) : ∃ ta : MulAut (SurfacePi1 g p),
    (∀ w, ta w = handleTwistAFwd g p j₀ w) ∧ ta ∈ PModImageCarrier g p := by
  have h1 : (twAInv g p j₀).comp (handleTwistAFwd g p j₀) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    rintro (j | j | i)
    · simp [twAInv, handleTwistAFwd, genA]
    · by_cases h : j = j₀
      · subst h; simp [twAInv, handleTwistAFwd, genA, genB]
      · simp [twAInv, handleTwistAFwd, genA, genB, h]
    · simp [twAInv, handleTwistAFwd, genX]
  have h2 : (handleTwistAFwd g p j₀).comp (twAInv g p j₀) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    rintro (j | j | i)
    · simp [twAInv, handleTwistAFwd, genA]
    · by_cases h : j = j₀
      · subst h; simp [twAInv, handleTwistAFwd, genA, genB]
      · simp [twAInv, handleTwistAFwd, genA, genB, h]
    · simp [twAInv, handleTwistAFwd, genX]
  let t : MulAut (SurfacePi1 g p) := MonoidHom.toMulEquiv _ _ h1 h2
  have ht : ∀ w, t w = handleTwistAFwd g p j₀ w := fun w => rfl
  refine ⟨t, ht, pmod_of_fix _ ?_ ?_⟩
  · intro j
    rw [ht]
    by_cases h : j = j₀
    · subst h; simp [OMA.S_mo_360904.comm, handleTwistAFwd, genA, genB] <;> group
    · simp [OMA.S_mo_360904.comm, handleTwistAFwd, genA, genB, h]
  · intro i
    rw [ht]
    simp [handleTwistAFwd, genX]

theorem twistB (g p : ℕ) (j₀ : Fin g) : ∃ tb : MulAut (SurfacePi1 g p),
    (∀ w, tb w = handleTwistBFwd g p j₀ w) ∧ tb ∈ PModImageCarrier g p := by
  have h1 : (twBInv g p j₀).comp (handleTwistBFwd g p j₀) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    rintro (j | j | i)
    · by_cases h : j = j₀
      · subst h; simp [twBInv, handleTwistBFwd, genA, genB]
      · simp [twBInv, handleTwistBFwd, genA, genB, h]
    · simp [twBInv, handleTwistBFwd, genB]
    · simp [twBInv, handleTwistBFwd, genX]
  have h2 : (handleTwistBFwd g p j₀).comp (twBInv g p j₀) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    rintro (j | j | i)
    · by_cases h : j = j₀
      · subst h; simp [twBInv, handleTwistBFwd, genA, genB]
      · simp [twBInv, handleTwistBFwd, genA, genB, h]
    · simp [twBInv, handleTwistBFwd, genB]
    · simp [twBInv, handleTwistBFwd, genX]
  let t : MulAut (SurfacePi1 g p) := MonoidHom.toMulEquiv _ _ h1 h2
  have ht : ∀ w, t w = handleTwistBFwd g p j₀ w := fun w => rfl
  refine ⟨t, ht, pmod_of_fix _ ?_ ?_⟩
  · intro j
    rw [ht]
    by_cases h : j = j₀
    · subst h; simp [OMA.S_mo_360904.comm, handleTwistBFwd, genA, genB] <;> group
    · simp [OMA.S_mo_360904.comm, handleTwistBFwd, genA, genB, h]
  · intro i
    rw [ht]
    simp [handleTwistBFwd, genX]

theorem bdry_pmod (g p : ℕ) : bdryTwist g p ∈ PModImageCarrier g p := by
  refine ⟨?_, fun i => ⟨boundaryElem g p, ?_⟩⟩
  · unfold IsBdryFixing bdryTwist; rw [MulAut.conj_apply]; group
  · simp [bdryTwist, MulAut.conj_apply]

theorem surj (g p : ℕ) (σ : Equiv.Perm (Fin p)) :
    ∃ φ ∈ ModImageCarrier g p, InducesPerm g p φ σ := by
  cases p with
  | zero =>
    refine ⟨1, ⟨bf_one _ _, 1, ip_one _ _⟩, ?_⟩
    rw [show σ = 1 from Equiv.ext fun i => i.elim0]
    exact ip_one _ _
  | succ n =>
    have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction hσ using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨σk, _, _, hm, hp, _⟩ := braid g (n + 1) i.val (by omega)
      exact ⟨σk, hm, hp⟩
    | one => exact ⟨1, ⟨bf_one _ _, 1, ip_one _ _⟩, ip_one _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨φ, hφ, hφx⟩ := hx
      obtain ⟨ψ, hψ, hψy⟩ := hy
      exact ⟨φ * ψ, mod_mul hφ hψ, ip_mul hφx hψy⟩


theorem cap_x (g p : ℕ) (i : Fin p) : capHom g p (genX g p i) = 1 := by simp [capHom, genX]
theorem cap_a (g p : ℕ) (j : Fin g) : capHom g p (genA g p j) = genA g 0 j := by
  simp [capHom, genA]
theorem cap_b (g p : ℕ) (j : Fin g) : capHom g p (genB g p j) = genB g 0 j := by
  simp [capHom, genB]
theorem incl_a (g p : ℕ) (j : Fin g) : inclGenusHom g p (genA g 0 j) = genA g p j := by
  simp [inclGenusHom, genA]
theorem incl_b (g p : ℕ) (j : Fin g) : inclGenusHom g p (genB g 0 j) = genB g p j := by
  simp [inclGenusHom, genB]

theorem cap_incl (g p : ℕ) (u : SurfacePi1 g 0) : capHom g p (inclGenusHom g p u) = u := by
  have : (capHom g p).comp (inclGenusHom g p) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    rintro (j | j | i)
    · exact (congrArg (capHom g p) (incl_a g p j)).trans (cap_a g p j)
    · exact (congrArg (capHom g p) (incl_b g p j)).trans (cap_b g p j)
    · exact i.elim0
  exact DFunLike.congr_fun this u

theorem punct0 (g : ℕ) : puncturePart g 0 = 1 := by simp [puncturePart]

theorem cap_bdry (g p : ℕ) : capHom g p (boundaryElem g p) = boundaryElem g 0 := by
  rw [boundaryElem, boundaryElem, map_mul, punct0, mul_one]
  have h2 : capHom g p (puncturePart g p) = 1 := by
    simp [puncturePart, map_list_prod, List.map_ofFn, Function.comp_def, cap_x]
  rw [h2, mul_one]
  simp [genusPart, map_list_prod, List.map_ofFn, Function.comp_def, OMA.S_mo_360904.comm,
    cap_a, cap_b]

def descHom {g p : ℕ} (φ : MulAut (SurfacePi1 g p)) : SurfacePi1 g 0 →* SurfacePi1 g 0 :=
  (capHom g p).comp ((φ.toMonoidHom).comp (inclGenusHom g p))

theorem desc_spec {g p : ℕ} (φ : MulAut (SurfacePi1 g p)) (σ : Equiv.Perm (Fin p))
    (h : InducesPerm g p φ σ) (w : SurfacePi1 g p) :
    capHom g p (φ w) = descHom φ (capHom g p w) := by
  have : (capHom g p).comp φ.toMonoidHom = (descHom φ).comp (capHom g p) := by
    apply FreeGroup.ext_hom
    rintro (j | j | i)
    · show capHom g p (φ (genA g p j)) = capHom g p (φ (inclGenusHom g p (capHom g p (genA g p j))))
      rw [cap_a, incl_a]
    · show capHom g p (φ (genB g p j)) = capHom g p (φ (inclGenusHom g p (capHom g p (genB g p j))))
      rw [cap_b, incl_b]
    · show capHom g p (φ (genX g p i)) = descHom φ (capHom g p (genX g p i))
      obtain ⟨v, hv⟩ := h i
      rw [hv, cap_x, map_one]
      simp [cap_x]
  exact DFunLike.congr_fun this w

theorem part3a (g p : ℕ) : ∀ φ ∈ ModImageCarrier g p,
    ∃! ψ : MulAut (SurfacePi1 g 0),
      ψ ∈ ModImageCarrier g 0 ∧
      ∀ w : SurfacePi1 g p, capHom g p (φ w) = ψ (capHom g p w) := by
  intro φ ⟨hb, σ, hσ⟩
  have h1 : (descHom φ⁻¹).comp (descHom φ) = MonoidHom.id _ := by
    refine MonoidHom.ext fun u => ?_
    show descHom φ⁻¹ (descHom φ u) = u
    rw [← cap_incl g p u, ← desc_spec φ σ hσ, ← desc_spec φ⁻¹ σ⁻¹ (ip_inv hσ),
      MulAut.inv_apply_self]
  have h2 : (descHom φ).comp (descHom φ⁻¹) = MonoidHom.id _ := by
    refine MonoidHom.ext fun u => ?_
    show descHom φ (descHom φ⁻¹ u) = u
    rw [← cap_incl g p u, ← desc_spec φ⁻¹ σ⁻¹ (ip_inv hσ), ← desc_spec φ σ hσ,
      MulAut.apply_inv_self]
  refine ⟨MonoidHom.toMulEquiv _ _ h1 h2, ⟨⟨?_, 1, fun i => i.elim0⟩, fun w => desc_spec φ σ hσ w⟩, ?_⟩
  · show descHom φ (boundaryElem g 0) = boundaryElem g 0
    rw [← cap_bdry g p, ← desc_spec φ σ hσ, show φ (boundaryElem g p) = boundaryElem g p from hb]
  · rintro ψ ⟨_, hψ⟩
    refine MulEquiv.ext fun u => ?_
    rw [← cap_incl g p u, ← hψ, desc_spec φ σ hσ]
    rfl

def extHom {g p : ℕ} (ψ : MulAut (SurfacePi1 g 0)) : SurfacePi1 g p →* SurfacePi1 g p :=
  FreeGroup.lift fun s =>
    match s with
    | .a j => inclGenusHom g p (ψ (genA g 0 j))
    | .b j => inclGenusHom g p (ψ (genB g 0 j))
    | .x i => genX g p i

theorem ext_a {g p : ℕ} (ψ : MulAut (SurfacePi1 g 0)) (j : Fin g) :
    extHom (p := p) ψ (genA g p j) = inclGenusHom g p (ψ (genA g 0 j)) := by
  simp [extHom, genA]
theorem ext_b {g p : ℕ} (ψ : MulAut (SurfacePi1 g 0)) (j : Fin g) :
    extHom (p := p) ψ (genB g p j) = inclGenusHom g p (ψ (genB g 0 j)) := by
  simp [extHom, genB]
theorem ext_x {g p : ℕ} (ψ : MulAut (SurfacePi1 g 0)) (i : Fin p) :
    extHom (p := p) ψ (genX g p i) = genX g p i := by
  simp [extHom, genX]

theorem ext_incl {g p : ℕ} (ψ : MulAut (SurfacePi1 g 0)) (u : SurfacePi1 g 0) :
    extHom (p := p) ψ (inclGenusHom g p u) = inclGenusHom g p (ψ u) := by
  have : (extHom (p := p) ψ).comp (inclGenusHom g p) = (inclGenusHom g p).comp ψ.toMonoidHom := by
    apply FreeGroup.ext_hom
    rintro (j | j | i)
    · show extHom ψ (inclGenusHom g p (genA g 0 j)) = inclGenusHom g p (ψ (genA g 0 j))
      rw [incl_a, ext_a]
    · show extHom ψ (inclGenusHom g p (genB g 0 j)) = inclGenusHom g p (ψ (genB g 0 j))
      rw [incl_b, ext_b]
    · exact i.elim0
  exact DFunLike.congr_fun this u

theorem ext_cap {g p : ℕ} (ψ : MulAut (SurfacePi1 g 0)) (w : SurfacePi1 g p) :
    capHom g p (extHom ψ w) = ψ (capHom g p w) := by
  have : (capHom g p).comp (extHom (p := p) ψ) = ψ.toMonoidHom.comp (capHom g p) := by
    apply FreeGroup.ext_hom
    rintro (j | j | i)
    · show capHom g p (extHom ψ (genA g p j)) = ψ (capHom g p (genA g p j))
      rw [ext_a, cap_incl, cap_a]
    · show capHom g p (extHom ψ (genB g p j)) = ψ (capHom g p (genB g p j))
      rw [ext_b, cap_incl, cap_b]
    · show capHom g p (extHom ψ (genX g p i)) = ψ (capHom g p (genX g p i))
      rw [ext_x, cap_x, map_one]
  exact DFunLike.congr_fun this w

theorem ext_inv' {g p : ℕ} (ψ ψ' : MulAut (SurfacePi1 g 0)) (h : ∀ u, ψ' (ψ u) = u) :
    (extHom (p := p) ψ').comp (extHom ψ) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  rintro (j | j | i)
  · show extHom ψ' (extHom ψ (genA g p j)) = genA g p j
    rw [ext_a, ext_incl, h, incl_a]
  · show extHom ψ' (extHom ψ (genB g p j)) = genB g p j
    rw [ext_b, ext_incl, h, incl_b]
  · show extHom ψ' (extHom ψ (genX g p i)) = genX g p i
    rw [ext_x, ext_x]

theorem part3b (g p : ℕ) : ∀ ψ ∈ ModImageCarrier g 0,
    ∃ φ ∈ PModImageCarrier g p,
      (∀ w : SurfacePi1 g 0, φ (inclGenusHom g p w) = inclGenusHom g p (ψ w)) ∧
      (∀ i : Fin p, φ (genX g p i) = genX g p i) ∧
      (∀ w : SurfacePi1 g p, capHom g p (φ w) = ψ (capHom g p w)) := by
  intro ψ hψ
  let Φ : MulAut (SurfacePi1 g p) := MonoidHom.toMulEquiv (extHom ψ) (extHom ψ⁻¹)
    (ext_inv' ψ ψ⁻¹ (MulAut.inv_apply_self _ ψ)) (ext_inv' ψ⁻¹ ψ (MulAut.apply_inv_self _ ψ))
  refine ⟨Φ, ⟨?_, fun i => ⟨1, ?_⟩⟩, fun w => ext_incl ψ w, fun i => ext_x ψ i,
    fun w => ext_cap ψ w⟩
  · show extHom ψ (boundaryElem g p) = boundaryElem g p
    have hg : genusPart g p = inclGenusHom g p (genusPart g 0) := by
      simp [genusPart, map_list_prod, List.map_ofFn, Function.comp_def, OMA.S_mo_360904.comm,
        incl_a, incl_b]
    have hψ0 : ψ (genusPart g 0) = genusPart g 0 := by
      have := hψ.1
      unfold IsBdryFixing boundaryElem at this
      rwa [punct0, mul_one] at this
    rw [boundaryElem, map_mul, hg, ext_incl, hψ0, punct_fix_all (extHom ψ) (ext_x ψ)]
  · show extHom ψ (genX g p i) = _
    rw [ext_x]; simp


theorem rev_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).reverse = List.ofFn (fun i => f i.rev) := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map, ← List.map_reverse, List.finRange_reverse, List.map_map]
  rfl

theorem part4 (g : ℕ) :
    (∀ φ ∈ ModImageCarrier g 0, PreservesSympJ g (abMatrix g φ)) ∧
    (∃ τ : MulAut (SurfacePi1 g 0),
      (∀ w, τ w = orientRevFwd g w) ∧
      τ (boundaryElem g 0) = (boundaryElem g 0)⁻¹ ∧
      (1 ≤ g → τ ∉ ModImageCarrier g 0 ∧ ¬ PreservesSympJ g (abMatrix g τ))) := by
  refine ⟨fun φ hφ r s => ?_, ?_⟩
  · rw [sympl_key, show φ (boundaryElem g 0) = boundaryElem g 0 from hφ.1, bdry_ev]
  · have hrev : (orientRevFwd g).comp (orientRevFwd g) = MonoidHom.id _ := by
      apply FreeGroup.ext_hom
      rintro (j | j | i)
      · simp [orientRevFwd, genA, genB]
      · simp [orientRevFwd, genA, genB]
      · exact i.elim0
    let τ : MulAut (SurfacePi1 g 0) := MonoidHom.toMulEquiv _ _ hrev hrev
    have hτ : ∀ w, τ w = orientRevFwd g w := fun w => rfl
    have hτb : τ (boundaryElem g 0) = (boundaryElem g 0)⁻¹ := by
      rw [hτ, boundaryElem, punct0, mul_one, genusPart, map_list_prod, List.map_ofFn,
        List.prod_inv_reverse, List.map_ofFn, rev_ofFn]
      congr 1
    refine ⟨τ, hτ, hτb, fun hg => ?_⟩
    have hJ : sympJ g (.inl ⟨0, hg⟩) (.inr ⟨0, hg⟩) = 1 := by simp [sympJ]
    refine ⟨?_, ?_⟩
    · rintro ⟨hbf, _⟩
      have := ev_bdry_inv g (.inl ⟨0, hg⟩) (.inr ⟨0, hg⟩)
      rw [← hτb, show τ (boundaryElem g 0) = boundaryElem g 0 from hbf, bdry_ev, hJ] at this
      omega
    · intro hP
      have := hP (.inl ⟨0, hg⟩) (.inr ⟨0, hg⟩)
      rw [sympl_key, hτb, ev_bdry_inv, hJ] at this
      omega

theorem part5a : ∀ φ ∈ ModImageCarrier 0 1, φ = 1 := by
  intro φ hφ
  have h0 : φ (genX 0 1 0) = genX 0 1 0 := by
    have := hφ.1
    unfold IsBdryFixing boundaryElem genusPart puncturePart at this
    simpa [List.ofFn_succ] using this
  have : φ.toMonoidHom = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    rintro (j | j | i)
    · exact j.elim0
    · exact j.elim0
    · rw [Fin.fin_one_eq_zero i]; exact h0
  exact MulEquiv.ext fun w => DFunLike.congr_fun this w

theorem part5b : ∃ σ0 : MulAut (SurfacePi1 0 2),
    (∀ w, σ0 w = artinBraidFwd 0 2 0 (by omega) w) ∧
    σ0 ∈ ModImageCarrier 0 2 ∧ σ0 ≠ 1 ∧ σ0 * σ0 = bdryTwist 0 2 := by
  obtain ⟨σ0, h1, _, hm, hip, _⟩ := braid 0 2 0 (by omega)
  refine ⟨σ0, h1, hm, ?_, ?_⟩
  · intro h
    rw [h] at hip
    have h2 := Equiv.ext_iff.mp (ip_unique hip (ip_one 0 2)) ⟨0, by omega⟩
    simp at h2
  · have hb : boundaryElem 0 2 = genX 0 2 ⟨0, by omega⟩ * genX 0 2 ⟨0 + 1, by omega⟩ := by
      simp [boundaryElem, genusPart, puncturePart, List.ofFn_succ]
    have : (σ0 * σ0).toMonoidHom = (bdryTwist 0 2).toMonoidHom := by
      apply FreeGroup.ext_hom
      rintro (j | j | ⟨_ | _ | n, hi⟩)
      · exact j.elim0
      · exact j.elim0
      · show σ0 (σ0 (genX 0 2 ⟨0, hi⟩)) = bdryTwist 0 2 (genX 0 2 ⟨0, hi⟩)
        rw [h1, h1, fwd_k, map_mul, map_mul, map_inv, fwd_k, fwd_k1, bdryTwist,
          MulAut.conj_apply, hb]
        group
      · show σ0 (σ0 (genX 0 2 ⟨0 + 1, hi⟩)) = bdryTwist 0 2 (genX 0 2 ⟨0 + 1, hi⟩)
        rw [h1, h1, fwd_k1, fwd_k, bdryTwist, MulAut.conj_apply, hb]
        group
      · omega
    exact MulEquiv.ext fun w => DFunLike.congr_fun this w

theorem part5c : ∃ ta tb : MulAut (SurfacePi1 1 0),
       ta ∈ ModImageCarrier 1 0 ∧
       tb ∈ ModImageCarrier 1 0 ∧
       (∀ w, ta w = handleTwistAFwd 1 0 ⟨0, by omega⟩ w) ∧
       (∀ w, tb w = handleTwistBFwd 1 0 ⟨0, by omega⟩ w) ∧
       abMatrix 1 ta (.inl ⟨0, by omega⟩) (.inl ⟨0, by omega⟩) = 1 ∧
       abMatrix 1 ta (.inl ⟨0, by omega⟩) (.inr ⟨0, by omega⟩) = 1 ∧
       abMatrix 1 ta (.inr ⟨0, by omega⟩) (.inl ⟨0, by omega⟩) = 0 ∧
       abMatrix 1 ta (.inr ⟨0, by omega⟩) (.inr ⟨0, by omega⟩) = 1 ∧
       abMatrix 1 tb (.inl ⟨0, by omega⟩) (.inl ⟨0, by omega⟩) = 1 ∧
       abMatrix 1 tb (.inl ⟨0, by omega⟩) (.inr ⟨0, by omega⟩) = 0 ∧
       abMatrix 1 tb (.inr ⟨0, by omega⟩) (.inl ⟨0, by omega⟩) = 1 ∧
       abMatrix 1 tb (.inr ⟨0, by omega⟩) (.inr ⟨0, by omega⟩) = 1 := by
  obtain ⟨ta, hta, hta'⟩ := twistA 1 0 ⟨0, by omega⟩
  obtain ⟨tb, htb, htb'⟩ := twistB 1 0 ⟨0, by omega⟩
  refine ⟨ta, tb, ⟨hta'.1, 1, hta'.2⟩, ⟨htb'.1, 1, htb'.2⟩, hta, htb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [abMatrix, genusIdxToGen, hta, htb, handleTwistAFwd, handleTwistBFwd, genA, genB]

end OMA.P_mo_360904

open OMA.P_mo_360904

theorem OMA.solution : type_of% @OMA.S_mo_360904.main := by
  refine ⟨fun g p => ⟨⟨bf_one g p, 1, ip_one g p⟩, fun φ ψ h1 h2 => mod_mul h1 h2,
      fun φ h => mod_inv h, ⟨bf_one g p, ip_one g p⟩,
      fun φ ψ h1 h2 => ⟨bf_mul h1.1 h2.1, ?_⟩, fun φ h => ⟨bf_inv h.1, ?_⟩,
      fun φ h => ⟨h.1, 1, h.2⟩, fun φ σ τ h1 h2 => ip_unique h1 h2,
      fun φ ψ σ τ h1 h2 => ip_mul h1 h2, fun φ σ h => ip_inv h, surj g p⟩,
    fun g p => ⟨fun k hk => braid g p k hk, fun k l hk hl h => braid_comm g p k l hk hl h,
      fun k hk2 => braid_rel g p k hk2, fun j => ⟨twistA g p j, twistB g p j⟩, bdry_pmod g p⟩,
    fun g p => ⟨part3a g p, part3b g p⟩, part4, part5a, part5b, part5c⟩
  · have := ip_mul h1.2 h2.2; rwa [one_mul] at this
  · have := ip_inv h.2; rwa [inv_one] at this
