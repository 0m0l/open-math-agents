import OMAStatements.S_mo_512635
import Mathlib
-- Credit: @pankajarm
-- Proof follows the regular periodic decomposition idea of J. Banks (1997), done combinatorially.

open OMA.S_mo_512635

namespace OMA.P512635

variable {α : Type}

def Agr (m : ℕ) (y z : ℤ → α) : Prop := ∀ i : ℤ, i.natAbs ≤ m → y i = z i

def sh (c : ℤ) (y : ℤ → α) : ℤ → α := fun i => y (i + c)

def CTrans (X : Set (ℤ → α)) (n : ℕ) : Prop :=
  ∀ y1 ∈ X, ∀ y2 ∈ X, ∀ m : ℕ, ∃ k : ℕ, 0 < k ∧ ∃ z ∈ X,
    Agr m z y1 ∧ Agr m (sh ((k * n : ℕ) : ℤ) z) y2

def CClosed (X : Set (ℤ → α)) : Prop := ∀ y, (∀ m, ∃ z ∈ X, Agr m z y) → y ∈ X

def SInv (X : Set (ℤ → α)) : Prop := ∀ c : ℤ, ∀ y ∈ X, sh c y ∈ X

theorem agr_refl (m : ℕ) (y : ℤ → α) : Agr m y y := fun _ _ => rfl

theorem agr_symm {m : ℕ} {y z : ℤ → α} (h : Agr m y z) : Agr m z y :=
  fun i hi => (h i hi).symm

theorem agr_trans {m : ℕ} {y z w : ℤ → α} (h1 : Agr m y z) (h2 : Agr m z w) : Agr m y w :=
  fun i hi => (h1 i hi).trans (h2 i hi)

theorem agr_mono {m m' : ℕ} (h : m' ≤ m) {y z : ℤ → α} (h1 : Agr m y z) : Agr m' y z :=
  fun i hi => h1 i (le_trans hi h)

theorem sh_sh (a b : ℤ) (y : ℤ → α) : sh a (sh b y) = sh (a + b) y := by
  funext i; simp only [sh]; congr 1; ring

theorem sh_zero (y : ℤ → α) : sh 0 y = y := by
  funext i; simp [sh]

theorem sh_apply (c i : ℤ) (y : ℤ → α) : sh c y i = y (i + c) := rfl

theorem agr_sh {m : ℕ} (c : ℤ) {y z : ℤ → α} (h : Agr (m + c.natAbs) y z) :
    Agr m (sh c y) (sh c z) := by
  intro i hi
  simp only [sh]
  apply h
  have := Int.natAbs_add_le i c
  omega

theorem iterate_shift (k : ℕ) (y : ℤ → α) : shift^[k] y = sh (k : ℤ) y := by
  induction k generalizing y with
  | zero => simp [sh_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    funext i; simp only [sh, shift]; congr 1; push_cast; ring

section topo

variable [TopologicalSpace α] [DiscreteTopology α]

theorem cyl_open (m : ℕ) (y : ℤ → α) : IsOpen {z : ℤ → α | Agr m z y} := by
  have : {z : ℤ → α | Agr m z y} =
      ⋂ i ∈ Finset.Icc (-(m : ℤ)) m, {z : ℤ → α | z i = y i} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Icc, Agr]
    constructor
    · intro h i hi; exact h i (by omega)
    · intro h i hi; exact h i (by omega)
  rw [this]
  apply isOpen_biInter_finset
  intro i _
  show IsOpen ((fun z : ℤ → α => z i) ⁻¹' {y i})
  exact (isOpen_discrete _).preimage (continuous_apply i)

theorem open_cyl {U : Set (ℤ → α)} (hU : IsOpen U) {y : ℤ → α} (hy : y ∈ U) :
    ∃ m : ℕ, ∀ z, Agr m z y → z ∈ U := by
  rw [isOpen_pi_iff] at hU
  obtain ⟨I, u, hu, hsub⟩ := hU y hy
  refine ⟨I.sup Int.natAbs, fun z hz => hsub ?_⟩
  intro a ha
  rw [hz a (Finset.le_sup (f := Int.natAbs) ha)]
  exact (hu a ha).2

theorem trans_iff (X : Set (ℤ → α)) (n : ℕ) :
    IsTransitivePower X n ↔ 0 < n ∧ CTrans X n := by
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun y1 hy1 y2 hy2 m => ?_⟩
    obtain ⟨k, hk, z, ⟨hzX, hzU⟩, hzV⟩ := h _ _ (cyl_open m y1) (cyl_open m y2)
      ⟨y1, hy1, agr_refl m y1⟩ ⟨y2, hy2, agr_refl m y2⟩
    rw [iterate_shift] at hzV
    exact ⟨k, hk, z, hzX, hzU, hzV⟩
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun U V hU hV ⟨y1, hy1X, hy1U⟩ ⟨y2, hy2X, hy2V⟩ => ?_⟩
    obtain ⟨m1, hm1⟩ := open_cyl hU hy1U
    obtain ⟨m2, hm2⟩ := open_cyl hV hy2V
    obtain ⟨k, hk, z, hzX, h1, h2⟩ := h y1 hy1X y2 hy2X (max m1 m2)
    refine ⟨k, hk, z, ⟨hzX, hm1 z (agr_mono (le_max_left _ _) h1)⟩, ?_⟩
    rw [iterate_shift]
    exact hm2 _ (agr_mono (le_max_right _ _) h2)

theorem closed_iff (X : Set (ℤ → α)) : IsClosed X ↔ CClosed X := by
  constructor
  · intro hX y hy
    rw [← hX.closure_eq, mem_closure_iff]
    intro U hU hyU
    obtain ⟨m, hm⟩ := open_cyl hU hyU
    obtain ⟨z, hzX, hz⟩ := hy m
    exact ⟨z, hm z hz, hzX⟩
  · intro hX
    apply isClosed_of_closure_subset
    intro y hy
    rw [mem_closure_iff] at hy
    apply hX
    intro m
    obtain ⟨z, hz1, hz2⟩ := hy _ (cyl_open m y) (agr_refl m y)
    exact ⟨z, hz2, hz1⟩

end topo

theorem sinv_of (X : Set (ℤ → α)) (h : ∀ x : ℤ → α, x ∈ X ↔ shift x ∈ X) : SInv X := by
  have h1 : ∀ y : ℤ → α, sh 1 y = shift y := fun y => rfl
  have hp : ∀ y ∈ X, sh 1 y ∈ X := fun y hy => by rw [h1]; exact (h y).mp hy
  have hm : ∀ y ∈ X, sh (-1) y ∈ X := fun y hy => by
    apply (h _).mpr
    rw [← h1, sh_sh]; norm_num [sh_zero]; exact hy
  intro c
  induction c using Int.induction_on with
  | zero => intro y hy; rw [sh_zero]; exact hy
  | succ n ih =>
    intro y hy
    have := hp _ (ih y hy)
    rw [sh_sh, add_comm] at this; exact this
  | pred n ih =>
    intro y hy
    have := hm _ (ih y hy)
    rw [sh_sh] at this
    have e : -1 + -(n : ℤ) = -(n : ℤ) - 1 := by ring
    rw [e] at this; exact this

theorem shift_of_sinv (X : Set (ℤ → α)) (h : SInv X) : ∀ x : ℤ → α, x ∈ X ↔ shift x ∈ X := by
  intro x
  constructor
  · intro hx; exact h 1 x hx
  · intro hx
    have := h (-1) _ hx
    have e : sh (-1) (shift x) = x := by
      show sh (-1) (sh 1 x) = x
      rw [sh_sh]; norm_num [sh_zero]
    rw [e] at this; exact this

theorem ctrans_dvd (X : Set (ℤ → α)) (a b : ℕ) (hb : 0 < b) (h : CTrans X (a * b)) :
    CTrans X a := by
  intro y1 hy1 y2 hy2 m
  obtain ⟨k, hk, z, hz, h1, h2⟩ := h y1 hy1 y2 hy2 m
  refine ⟨k * b, Nat.mul_pos hk hb, z, hz, h1, ?_⟩
  · have e : k * b * a = k * (a * b) := by ring
    rw [e]; exact h2

end OMA.P512635

namespace OMA.P512635

variable {α : Type}

theorem ctrans_large (X : Set (ℤ → α)) (hS : SInv X) (h1 : CTrans X 1) :
    ∀ z ∈ X, ∀ y ∈ X, ∀ R m N : ℕ, ∃ p : ℕ × (ℤ → α), N ≤ p.1 ∧ p.2 ∈ X ∧
      Agr R p.2 z ∧ Agr m (sh (p.1 : ℤ) p.2) y := by
  intro z hz y hy R m N
  obtain ⟨k, hk, w, hw, ha, hb⟩ := h1 z hz (sh (-(N : ℤ)) y) (hS _ y hy) (R + m + N)
  refine ⟨(k + N, w), by simp, hw, agr_mono (by omega) ha, ?_⟩
  intro i hi
  have := hb (i + N) (by have := Int.natAbs_add_le i N; simp at this ⊢; omega)
  simp only [sh, Nat.mul_one] at this ⊢
  rw [show i + ((k + N : ℕ) : ℤ) = i + N + (k : ℤ) by push_cast; ring, this]
  congr 1; ring

theorem agr_iff_rw (m : ℕ) (y z : ℤ → α) :
    Agr m y z ↔ (fun j : Fin (2 * m + 1) => y ((j : ℤ) - m)) =
      (fun j : Fin (2 * m + 1) => z ((j : ℤ) - m)) := by
  constructor
  · intro h; funext j; apply h; have := j.2; omega
  · intro h i hi
    have := congrFun h ⟨(i + m).toNat, by omega⟩
    simp only at this
    rwa [show (((i + m).toNat : ℕ) : ℤ) - m = i by omega] at this

theorem targets_exist [Finite α] (X : Set (ℤ → α)) (x0 : ℤ → α) (hx0 : x0 ∈ X) :
    ∃ τ : ℕ → (ℤ → α) × ℕ, (∀ t, (τ t).1 ∈ X) ∧
      ∀ y ∈ X, ∀ m, ∃ a, (τ a).2 = m ∧ Agr m (τ a).1 y := by
  classical
  have : Nonempty (Σ m : ℕ, (Fin (2 * m + 1) → α)) := ⟨⟨0, fun _ => x0 0⟩⟩
  have : Countable (Σ m : ℕ, (Fin (2 * m + 1) → α)) := inferInstance
  obtain ⟨f, hf⟩ := exists_surjective_nat (Σ m : ℕ, (Fin (2 * m + 1) → α))
  let τ : ℕ → (ℤ → α) × ℕ := fun a =>
    if h : ∃ y ∈ X, (fun j : Fin (2 * (f a).1 + 1) => y ((j : ℤ) - (f a).1)) = (f a).2
    then (Classical.choose h, (f a).1) else (x0, (f a).1)
  refine ⟨τ, fun t => ?_, fun y hy m => ?_⟩
  · simp only [τ]; split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact hx0
  · obtain ⟨a, ha⟩ := hf ⟨m, fun j : Fin (2 * m + 1) => y ((j : ℤ) - m)⟩
    have h : ∃ y' ∈ X, (fun j : Fin (2 * (f a).1 + 1) => y' ((j : ℤ) - (f a).1)) = (f a).2 := by
      rw [ha]; exact ⟨y, hy, rfl⟩
    refine ⟨a, ?_, ?_⟩
    · simp only [τ, dif_pos h, ha]
    · simp only [τ, dif_pos h]
      have hs := (Classical.choose_spec h).2
      have key : ∀ (p : Σ m : ℕ, (Fin (2 * m + 1) → α)) (y' : ℤ → α),
          p = ⟨m, fun j : Fin (2 * m + 1) => y ((j : ℤ) - m)⟩ →
          (fun j : Fin (2 * p.1 + 1) => y' ((j : ℤ) - p.1)) = p.2 → Agr p.1 y' y := by
        rintro p y' rfl hy'; exact (agr_iff_rw m y' y).mpr hy'
      have hm : (f a).1 = m := by rw [ha]
      rw [← hm]
      exact key _ _ ha hs

noncomputable def seqT (X : Set (ℤ → α))
    (H : ∀ z ∈ X, ∀ y ∈ X, ∀ R m N : ℕ, ∃ p : ℕ × (ℤ → α), N ≤ p.1 ∧ p.2 ∈ X ∧
      Agr R p.2 z ∧ Agr m (sh (p.1 : ℤ) p.2) y)
    (τ : ℕ → (ℤ → α) × ℕ) (hτ : ∀ t, (τ t).1 ∈ X) (x0 : ℤ → α) (hx0 : x0 ∈ X) :
    ℕ → {z // z ∈ X} × ℕ
  | 0 => (⟨x0, hx0⟩, 0)
  | t + 1 =>
    let s := seqT X H τ hτ x0 hx0 t
    let c := Classical.choose (H s.1.1 s.1.2 (τ (Nat.unpair t).1).1 (hτ _) s.2
      (τ (Nat.unpair t).1).2 (s.2 + t + 1))
    (⟨c.2, (Classical.choose_spec (H s.1.1 s.1.2 (τ (Nat.unpair t).1).1 (hτ _) s.2
      (τ (Nat.unpair t).1).2 (s.2 + t + 1))).2.1⟩, c.1 + (τ (Nat.unpair t).1).2 + 1)

theorem trans_point [Finite α] (X : Set (ℤ → α)) (hC : CClosed X) (hS : SInv X)
    (hne : X.Nonempty) (h1 : CTrans X 1) :
    ∃ x ∈ X, ∀ y ∈ X, ∀ m N : ℕ, ∃ j : ℕ, N ≤ j ∧ Agr m (sh (j : ℤ) x) y := by
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨τ, hτ, hcov⟩ := targets_exist X x0 hx0
  have H := ctrans_large X hS h1
  let s := seqT X H τ hτ x0 hx0
  have hstep : ∀ t, ∃ k : ℕ, (s t).2 + t + 1 ≤ k ∧
      Agr (s t).2 (s (t + 1)).1.1 (s t).1.1 ∧
      Agr (τ (Nat.unpair t).1).2 (sh (k : ℤ) (s (t + 1)).1.1) (τ (Nat.unpair t).1).1 ∧
      (s (t + 1)).2 = k + (τ (Nat.unpair t).1).2 + 1 := by
    intro t
    have hc := Classical.choose_spec (H (s t).1.1 (s t).1.2 (τ (Nat.unpair t).1).1 (hτ _) (s t).2
      (τ (Nat.unpair t).1).2 ((s t).2 + t + 1))
    exact ⟨_, hc.1, hc.2.2.1, hc.2.2.2, rfl⟩
  have hR : ∀ t, t ≤ (s t).2 := by
    intro t
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      obtain ⟨k, hk, -, -, he⟩ := hstep t
      omega
  have hRm : ∀ t t', t ≤ t' → (s t).2 ≤ (s t').2 := by
    intro t t' h
    induction t', h using Nat.le_induction with
    | base => exact le_rfl
    | succ t' _ ih =>
      obtain ⟨k, hk, -, -, he⟩ := hstep t'
      omega
  have hchain : ∀ t t', t ≤ t' → Agr (s t).2 (s t').1.1 (s t).1.1 := by
    intro t t' h
    induction t', h using Nat.le_induction with
    | base => exact agr_refl _ _
    | succ t' ht ih =>
      obtain ⟨k, -, hA, -, -⟩ := hstep t'
      exact agr_trans (agr_mono (hRm t t' ht) hA) ih
  let x : ℤ → α := fun i => (s i.natAbs).1.1 i
  have hx : ∀ t, Agr (s t).2 x (s t).1.1 := by
    intro t i hi
    show (s i.natAbs).1.1 i = _
    rcases le_or_gt t i.natAbs with h | h
    · exact hchain t _ h i hi
    · exact (hchain _ t h.le i (hR _)).symm
  have hxX : x ∈ X := by
    apply hC
    intro m
    exact ⟨(s m).1.1, (s m).1.2, agr_mono (hR m) (agr_symm (hx m))⟩
  refine ⟨x, hxX, fun y hy m N => ?_⟩
  obtain ⟨a, ham, hay⟩ := hcov y hy m
  let t := Nat.pair a N
  have hut : Nat.unpair t = (a, N) := Nat.unpair_pair a N
  obtain ⟨k, hk, -, hv, he⟩ := hstep t
  rw [hut] at hv he
  simp only at hv he
  rw [ham] at hv he
  have htN : N ≤ t := Nat.right_le_pair a N
  refine ⟨k, by omega, ?_⟩
  intro i hi
  have e1 := hx (t + 1) (i + k) (by have := Int.natAbs_add_le i k; simp at this; omega)
  show x (i + k) = y i
  rw [e1]
  have := hv i hi
  simp only [sh] at this
  rw [this, hay i hi]

end OMA.P512635

namespace OMA.P512635

variable {α : Type}

def Zs (X : Set (ℤ → α)) (x : ℤ → α) (n : ℕ) (r : ℤ) : Set (ℤ → α) :=
  {y | y ∈ X ∧ ∀ m N : ℕ, ∃ k : ℕ, N ≤ k ∧ Agr m (sh ((k : ℤ) * n + r) x) y}

def IntZ (X : Set (ℤ → α)) (x : ℤ → α) (n : ℕ) (r : ℤ) : Set (ℤ → α) :=
  {y | y ∈ X ∧ ∃ m : ℕ, ∀ w ∈ X, Agr m w y → w ∈ Zs X x n r}

theorem agr_sh' {m : ℕ} (c : ℤ) {y z : ℤ → α} (h : Agr (m + c.natAbs) y z) :
    Agr m (sh c y) (sh c z) := agr_sh c h

theorem zs_shift (X : Set (ℤ → α)) (hS : SInv X) (x : ℤ → α) (n : ℕ) (r c : ℤ) (y : ℤ → α)
    (hy : y ∈ Zs X x n r) : sh c y ∈ Zs X x n (r + c) := by
  refine ⟨hS c y hy.1, fun m N => ?_⟩
  obtain ⟨k, hk, ha⟩ := hy.2 (m + c.natAbs) N
  refine ⟨k, hk, ?_⟩
  have := agr_sh c ha
  rw [sh_sh] at this
  rwa [show c + ((k : ℤ) * n + r) = (k : ℤ) * n + (r + c) by ring] at this

theorem zs_unshift (X : Set (ℤ → α)) (hS : SInv X) (x : ℤ → α) (n : ℕ) (r c : ℤ) (y : ℤ → α)
    (hy : y ∈ Zs X x n (r + c)) : sh (-c) y ∈ Zs X x n r := by
  have := zs_shift X hS x n (r + c) (-c) y hy
  rwa [show r + c + -c = r by ring] at this

theorem sh_neg_sh (c : ℤ) (y : ℤ → α) : sh c (sh (-c) y) = y := by
  rw [sh_sh, add_neg_cancel, sh_zero]

theorem zs_sub (X : Set (ℤ → α)) (hS : SInv X) (x : ℤ → α) (n : ℕ) (a b c : ℤ)
    (h : Zs X x n a ⊆ Zs X x n b) : Zs X x n (a + c) ⊆ Zs X x n (b + c) := by
  intro y hy
  have h1 := h (zs_unshift X hS x n a c y hy)
  have h2 := zs_shift X hS x n b c _ h1
  rwa [sh_neg_sh] at h2

theorem zs_eq_shift (X : Set (ℤ → α)) (hS : SInv X) (x : ℤ → α) (n : ℕ) (a b c : ℤ)
    (h : Zs X x n a = Zs X x n b) : Zs X x n (a + c) = Zs X x n (b + c) :=
  Set.Subset.antisymm (zs_sub X hS x n a b c h.le) (zs_sub X hS x n b a c h.ge)

theorem zs_period (X : Set (ℤ → α)) (x : ℤ → α) (n : ℕ) (r : ℤ) :
    Zs X x n (r + n) = Zs X x n r := by
  ext y
  constructor
  · rintro ⟨hy, h⟩
    refine ⟨hy, fun m N => ?_⟩
    obtain ⟨k, hk, ha⟩ := h m N
    exact ⟨k + 1, by omega, by
      rwa [show ((k + 1 : ℕ) : ℤ) * n + r = (k : ℤ) * n + (r + n) by push_cast; ring]⟩
  · rintro ⟨hy, h⟩
    refine ⟨hy, fun m N => ?_⟩
    obtain ⟨k, hk, ha⟩ := h m (N + 1)
    refine ⟨k - 1, by omega, ?_⟩
    rwa [show ((k - 1 : ℕ) : ℤ) * n + (r + n) = (k : ℤ) * n + r by
      rw [Nat.cast_sub (by omega)]; push_cast; ring]

theorem zs_period_mul (X : Set (ℤ → α)) (hS : SInv X) (x : ℤ → α) (n : ℕ) (r t : ℤ) :
    Zs X x n (r + n * t) = Zs X x n r := by
  induction t using Int.induction_on with
  | zero => simp
  | succ t ih =>
    rw [show r + n * ((t : ℤ) + 1) = r + n * t + n by ring, zs_period, ih]
  | pred t ih =>
    have := zs_period X x n (r + n * (-(t : ℤ) - 1))
    rw [show r + n * (-(t : ℤ) - 1) + n = r + n * (-(t : ℤ)) by ring, ih] at this
    exact this.symm

theorem zs_closed (X : Set (ℤ → α)) (x : ℤ → α) (n : ℕ) (r : ℤ) (y : ℤ → α) (hy : y ∈ X)
    (h : ∀ m, ∃ w ∈ Zs X x n r, Agr m w y) : y ∈ Zs X x n r := by
  refine ⟨hy, fun m N => ?_⟩
  obtain ⟨w, hw, hwy⟩ := h m
  obtain ⟨k, hk, ha⟩ := hw.2 m N
  exact ⟨k, hk, agr_trans ha hwy⟩

theorem zs_key (X : Set (ℤ → α)) (hS : SInv X) (x : ℤ → α) (n : ℕ) (r : ℤ) (k0 : ℕ)
    (h : sh ((k0 : ℤ) * n) x ∈ Zs X x n r) : Zs X x n 0 ⊆ Zs X x n r := by
  have hj : ∀ j : ℕ, sh (((k0 + j : ℕ) : ℤ) * n) x ∈ Zs X x n r := by
    intro j
    have := zs_shift X hS x n r ((j : ℤ) * n) _ h
    rw [sh_sh] at this
    have e : Zs X x n (r + (j : ℤ) * n) = Zs X x n r := by
      rw [mul_comm]; exact zs_period_mul X hS x n r j
    rw [e] at this
    rwa [show ((k0 + j : ℕ) : ℤ) * n = (j : ℤ) * n + (k0 : ℤ) * n by push_cast; ring]
  intro y hy
  apply zs_closed X x n r y hy.1
  intro m
  obtain ⟨k, hk, ha⟩ := hy.2 m k0
  refine ⟨_, hj (k - k0), ?_⟩
  rw [show k0 + (k - k0) = k by omega]
  rw [add_zero] at ha
  exact ha

theorem zs_sub_eq (X : Set (ℤ → α)) (hS : SInv X) (x : ℤ → α) (n : ℕ) (hn : 0 < n) (c : ℤ)
    (h : Zs X x n 0 ⊆ Zs X x n c) : Zs X x n c = Zs X x n 0 := by
  have hc : ∀ r, Zs X x n r ⊆ Zs X x n (r + c) := by
    intro r
    have := zs_sub X hS x n 0 c r h
    rwa [zero_add, add_comm] at this
  have hj : ∀ j : ℕ, Zs X x n c ⊆ Zs X x n (c + c * j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      refine ih.trans ?_
      have := hc (c + c * j)
      rwa [show c + c * (j : ℤ) + c = c + c * ((j + 1 : ℕ) : ℤ) by push_cast; ring] at this
  refine Set.Subset.antisymm ?_ h
  have := hj (n - 1)
  rw [show c + c * ((n - 1 : ℕ) : ℤ) = 0 + n * c by
    rw [Nat.cast_sub (by omega)]; push_cast; ring, zs_period_mul X hS x n 0 c] at this
  exact this

end OMA.P512635

namespace OMA.P512635

variable {α : Type}

theorem intz_shift (X : Set (ℤ → α)) (hS : SInv X) (x : ℤ → α) (n : ℕ) (r c : ℤ) (y : ℤ → α)
    (hy : y ∈ IntZ X x n r) : sh c y ∈ IntZ X x n (r + c) := by
  obtain ⟨hyX, m, hm⟩ := hy
  refine ⟨hS c y hyX, m + c.natAbs, fun w hw hag => ?_⟩
  have h1 : Agr m (sh (-c) w) y := by
    have := agr_sh (-c) (m := m) (by rwa [Int.natAbs_neg])
      (y := w) (z := sh c y)
    rwa [sh_sh, neg_add_cancel, sh_zero] at this
  have h2 := zs_shift X hS x n r c _ (hm _ (hS _ w hw) h1)
  rwa [sh_neg_sh] at h2

theorem intz_of_agr (X : Set (ℤ → α)) (x : ℤ → α) (n : ℕ) (r : ℤ) (y : ℤ → α) (m : ℕ)
    (hm : ∀ w ∈ X, Agr m w y → w ∈ Zs X x n r) (w : ℤ → α) (hw : w ∈ X) (h : Agr m w y) :
    w ∈ IntZ X x n r :=
  ⟨hw, m, fun w' hw' h' => hm w' hw' (agr_trans h' h)⟩

theorem zs_disj (X : Set (ℤ → α)) (hS : SInv X) (x : ℤ → α) (hxX : x ∈ X)
    (hx : ∀ y ∈ X, ∀ m N : ℕ, ∃ j : ℕ, N ≤ j ∧ Agr m (sh (j : ℤ) x) y)
    (n : ℕ) (hn : 0 < n) (a b : ℤ) (y : ℤ → α) (ha : y ∈ IntZ X x n a)
    (hb : y ∈ IntZ X x n b) : Zs X x n a = Zs X x n b := by
  obtain ⟨hyX, ma, hma⟩ := ha
  obtain ⟨-, mb, hmb⟩ := hb
  obtain ⟨j, -, hj⟩ := hx y hyX (max ma mb) 0
  have hjX : sh (j : ℤ) x ∈ X := hS _ x hxX
  have hja := hma _ hjX (agr_mono (le_max_left _ _) hj)
  have hjb := hmb _ hjX (agr_mono (le_max_right _ _) hj)
  set s : ℕ := j % n
  set k : ℕ := j / n
  have hjk : (j : ℤ) = (k : ℤ) * n + s := by
    have h := Nat.div_add_mod j n
    have h2 : j = k * n + s := by simp only [k, s]; rw [Nat.mul_comm]; exact h.symm
    exact_mod_cast h2
  have e : sh (-(s : ℤ)) (sh (j : ℤ) x) = sh ((k : ℤ) * n) x := by
    rw [sh_sh, hjk]; congr 1; ring
  have ha' := zs_unshift X hS x n (a - s) s _ (by rwa [sub_add_cancel])
  have hb' := zs_unshift X hS x n (b - s) s _ (by rwa [sub_add_cancel] : sh (j : ℤ) x ∈ Zs X x n (b - s + s))
  rw [e] at ha' hb'
  have Ea := zs_sub_eq X hS x n hn _ (zs_key X hS x n _ k ha')
  have Eb := zs_sub_eq X hS x n hn _ (zs_key X hS x n _ k hb')
  have Ea' := zs_eq_shift X hS x n _ _ s Ea
  have Eb' := zs_eq_shift X hS x n _ _ s Eb
  rw [sub_add_cancel] at Ea' Eb'
  rw [Ea', Eb']

theorem zs_cover (X : Set (ℤ → α)) (x : ℤ → α)
    (hx : ∀ y ∈ X, ∀ m N : ℕ, ∃ j : ℕ, N ≤ j ∧ Agr m (sh (j : ℤ) x) y)
    (n : ℕ) (hn : 0 < n) (y : ℤ → α) (hy : y ∈ X) : ∃ r : ℕ, r < n ∧ y ∈ Zs X x n r := by
  by_contra hcon
  push Not at hcon
  have h : ∀ r : ℕ, r < n → ∃ m N : ℕ, ∀ k : ℕ, N ≤ k → ¬ Agr m (sh ((k : ℤ) * n + r) x) y := by
    intro r hr
    have := hcon r hr
    simp only [Zs, Set.mem_ofPred_eq, not_and, not_forall, not_exists] at this
    obtain ⟨m, N, hmN⟩ := this hy
    exact ⟨m, N, fun k hk ha => hmN k hk ha⟩
  choose! mf Nf hf using h
  obtain ⟨j, hj, hag⟩ := hx y hy (∑ r ∈ Finset.range n, mf r) ((∑ r ∈ Finset.range n, Nf r) * n)
  have hr : j % n < n := Nat.mod_lt _ hn
  apply hf (j % n) hr (j / n)
  · have h1 : Nf (j % n) ≤ ∑ r ∈ Finset.range n, Nf r :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hr)
    have h2 : (∑ r ∈ Finset.range n, Nf r) ≤ j / n := (Nat.le_div_iff_mul_le hn).mpr hj
    omega
  · have h1 : mf (j % n) ≤ ∑ r ∈ Finset.range n, mf r :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hr)
    have e : ((j / n : ℕ) : ℤ) * n + ((j % n : ℕ) : ℤ) = (j : ℤ) := by
      have h := Nat.div_add_mod j n
      have h2 : j / n * n + j % n = j := by rw [Nat.mul_comm]; exact h
      exact_mod_cast h2
    rw [e]
    exact agr_mono h1 hag

theorem zs_interior (X : Set (ℤ → α)) (x : ℤ → α)
    (hx : ∀ y ∈ X, ∀ m N : ℕ, ∃ j : ℕ, N ≤ j ∧ Agr m (sh (j : ℤ) x) y)
    (n : ℕ) (hn : 0 < n) (hne : X.Nonempty) : ∃ r : ℤ, ∃ y, y ∈ IntZ X x n r := by
  by_contra hcon
  push Not at hcon
  have claim : ∀ J : ℕ, ∃ w ∈ X, ∃ m : ℕ, ∀ w' ∈ X, Agr m w' w →
      ∀ r : ℕ, r < J → w' ∉ Zs X x n r := by
    intro J
    induction J with
    | zero =>
      obtain ⟨x0, hx0⟩ := hne
      exact ⟨x0, hx0, 0, fun _ _ _ r hr => absurd hr (Nat.not_lt_zero r)⟩
    | succ J ih =>
      obtain ⟨w, hw, m, hm⟩ := ih
      have hnot := hcon (J : ℤ) w
      simp only [IntZ, Set.mem_ofPred_eq, not_and, not_exists, not_forall] at hnot
      obtain ⟨w1, hw1, hw1a, hw1z⟩ := hnot hw m
      have hnz : ∃ m1 N1 : ℕ, ∀ k : ℕ, N1 ≤ k → ¬ Agr m1 (sh ((k : ℤ) * n + J) x) w1 := by
        simp only [Zs, Set.mem_ofPred_eq, not_and, not_forall, not_exists] at hw1z
        obtain ⟨m1, N1, h⟩ := hw1z hw1
        exact ⟨m1, N1, fun k hk ha => h k hk ha⟩
      obtain ⟨m1, N1, hm1⟩ := hnz
      refine ⟨w1, hw1, max m m1, fun w' hw' hag r hr => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | hr
      · exact hm w' hw' (agr_trans (agr_mono (le_max_left _ _) hag) hw1a) r hr
      · subst hr
        intro hz
        obtain ⟨k, hk, hk2⟩ := hz.2 m1 N1
        exact hm1 k hk (agr_trans hk2 (agr_mono (le_max_right _ _) hag))
  obtain ⟨w, hw, m, hm⟩ := claim n
  obtain ⟨r, hr, hz⟩ := zs_cover X x hx n hn w hw
  exact hm w hw (agr_refl _ _) r hr hz

end OMA.P512635

namespace OMA.P512635

variable {α : Type}

theorem banks [Finite α] (X : Set (ℤ → α)) (hC : CClosed X) (hS : SInv X) (hne : X.Nonempty)
    (h1 : CTrans X 1) (n : ℕ) (hn : 0 < n) (hnt : ¬ CTrans X n) :
    ∃ d : ℕ, 1 < d ∧ d ∣ n ∧ ∃ y0 ∈ X, ∃ y1 ∈ X, ∃ m0 m1 : ℕ,
      (∀ w ∈ X, ∀ j : ℕ, Agr m0 w y0 → Agr m1 (sh (j : ℤ) w) y1 → (d : ℤ) ∣ (j : ℤ) - 1) ∧
      (∀ w ∈ X, ∀ j : ℕ, Agr m0 w y0 → Agr m0 (sh (j : ℤ) w) y0 → (d : ℤ) ∣ (j : ℤ)) := by
  classical
  obtain ⟨x, hxX, hx⟩ := trans_point X hC hS hne h1
  let Hm : ℤ → Prop := fun c => Zs X x n c = Zs X x n 0
  have hHn : Hm n := by have := zs_period X x n 0; rwa [zero_add] at this
  have hadd : ∀ a b, Hm a → Hm b → Hm (a + b) := by
    intro a b ha hb
    have := zs_eq_shift X hS x n a 0 b ha
    rw [zero_add] at this
    show _ = _
    rw [this]; exact hb
  have hneg : ∀ a, Hm a → Hm (-a) := by
    intro a ha
    have := zs_eq_shift X hS x n 0 a (-a) ha.symm
    rw [zero_add, add_neg_cancel] at this
    exact this
  have hmul : ∀ a, Hm a → ∀ t : ℤ, Hm (a * t) := by
    intro a ha t
    induction t using Int.induction_on with
    | zero => show _ = _; rw [mul_zero]
    | succ t ih => rw [mul_add, mul_one]; exact hadd _ _ ih ha
    | pred t ih =>
      rw [show a * (-(t : ℤ) - 1) = a * (-(t : ℤ)) + -a by ring]
      exact hadd _ _ ih (hneg _ ha)
  have hex : ∃ d : ℕ, 0 < d ∧ Hm d := ⟨n, hn, hHn⟩
  set d := Nat.find hex with hd
  have hdspec : 0 < d ∧ Hm d := Nat.find_spec hex
  have hdmin : ∀ d' < d, ¬ (0 < d' ∧ Hm d') := fun d' h => Nat.find_min hex h
  have hiff : ∀ c, Hm c ↔ (d : ℤ) ∣ c := by
    intro c
    constructor
    · intro hc
      have hdz : (d : ℤ) ≠ 0 := by exact_mod_cast hdspec.1.ne'
      have hρ : Hm (c % d) := by
        rw [Int.emod_def, sub_eq_add_neg]
        exact hadd _ _ hc (hneg _ (hmul _ hdspec.2 _))
      by_contra hnd
      have h0 : c % (d : ℤ) ≠ 0 := fun h => hnd (Int.dvd_of_emod_eq_zero h)
      have hnn : 0 ≤ c % (d : ℤ) := Int.emod_nonneg _ hdz
      have hlt : c % (d : ℤ) < d := Int.emod_lt_of_pos _ (by exact_mod_cast hdspec.1)
      apply hdmin (c % (d : ℤ)).toNat (by omega)
      refine ⟨by omega, ?_⟩
      rw [Int.toNat_of_nonneg hnn]; exact hρ
    · rintro ⟨t, rfl⟩; exact hmul _ hdspec.2 t
  have hdn : d ∣ n := Int.natCast_dvd_natCast.mp ((hiff n).mp hHn)
  have hd1 : 1 < d := by
    by_contra hle
    have hd1 : d = 1 := by have := hdspec.1; omega
    have hall : ∀ c, Hm c := fun c => (hiff c).mpr (by rw [hd1]; exact one_dvd c)
    apply hnt
    have hz : ∀ y ∈ X, y ∈ Zs X x n 0 := by
      intro y hy
      obtain ⟨r, -, hr⟩ := zs_cover X x hx n hn y hy
      have := hall r
      simp only [Hm] at this
      rwa [this] at hr
    intro y1 hy1 y2 hy2 m
    obtain ⟨k1, -, hk1⟩ := (hz y1 hy1).2 m 0
    obtain ⟨k2, hk2, hk2'⟩ := (hz y2 hy2).2 m (k1 + 1)
    refine ⟨k2 - k1, by omega, sh ((k1 : ℤ) * n) x, hS _ _ hxX, by rwa [add_zero] at hk1, ?_⟩
    rw [sh_sh]
    rw [add_zero] at hk2'
    convert hk2' using 2
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; ring
  refine ⟨d, hd1, hdn, ?_⟩
  obtain ⟨r0, ys, hys⟩ := zs_interior X x hx n hn hne
  have hy0 := intz_shift X hS x n r0 (-r0) ys hys
  rw [add_neg_cancel] at hy0
  have hy1 := intz_shift X hS x n r0 (1 - r0) ys hys
  rw [show r0 + (1 - r0) = 1 by ring] at hy1
  obtain ⟨hy0X, m0, hm0⟩ := hy0
  obtain ⟨hy1X, m1, hm1⟩ := hy1
  refine ⟨_, hy0X, _, hy1X, m0, m1, ?_, ?_⟩
  · intro w hw j hw0 hw1
    have hwI := intz_of_agr X x n 0 _ m0 hm0 w hw hw0
    have hsI := intz_shift X hS x n 0 j w hwI
    have hs1 := intz_of_agr X x n 1 _ m1 hm1 _ (hS _ w hw) hw1
    have E := zs_disj X hS x hxX hx n hn _ _ _ hsI hs1
    have E2 := zs_eq_shift X hS x n _ _ (-1) E
    rw [show (0 : ℤ) + j + -1 = j - 1 by ring, show (1 : ℤ) + -1 = 0 by ring] at E2
    exact (hiff _).mp E2
  · intro w hw j hw0 hw1
    have hwI := intz_of_agr X x n 0 _ m0 hm0 w hw hw0
    have hsI := intz_shift X hS x n 0 j w hwI
    have hs1 := intz_of_agr X x n 0 _ m0 hm0 _ (hS _ w hw) hw1
    have E := zs_disj X hS x hxX hx n hn _ _ _ hsI hs1
    rw [zero_add] at E
    exact (hiff _).mp E

theorem ctrans_mul [Finite α] (X : Set (ℤ → α)) (hC : CClosed X) (hS : SInv X)
    (hne : X.Nonempty) (h1 : CTrans X 1) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hA : CTrans X a) (hB : CTrans X b) : CTrans X (a * b) := by
  by_contra hnt
  obtain ⟨d, hd1, hdn, y0, hy0, y1, hy1, m0, m1, hP, -⟩ :=
    banks X hC hS hne h1 (a * b) (Nat.mul_pos ha hb) hnt
  have hp : (Nat.minFac d).Prime := Nat.minFac_prime (by omega)
  have hpd : Nat.minFac d ∣ d := Nat.minFac_dvd d
  set p := Nat.minFac d
  have hnotp : ¬ CTrans X p := by
    intro h
    obtain ⟨k, hk, z, hz, h0, h1'⟩ := h y0 hy0 y1 hy1 (max m0 m1)
    have := hP z hz (k * p) (agr_mono (le_max_left _ _) h0) (agr_mono (le_max_right _ _) h1')
    have h2 : (p : ℤ) ∣ ((k * p : ℕ) : ℤ) - 1 :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hpd) this
    have h3 : (p : ℤ) ∣ ((k * p : ℕ) : ℤ) := by push_cast; exact dvd_mul_left _ _
    have h4 : (p : ℤ) ∣ 1 := by
      have := dvd_sub h3 h2
      rwa [sub_sub_cancel] at this
    have h5 : p ∣ 1 := by exact_mod_cast h4
    exact hp.one_lt.ne' (Nat.dvd_one.mp h5)
  rcases (Nat.Prime.dvd_mul hp).mp (dvd_trans hpd hdn) with h | h
  · obtain ⟨t, rfl⟩ := h
    exact hnotp (ctrans_dvd X p t (Nat.pos_of_ne_zero (by rintro rfl; simp at ha)) hA)
  · obtain ⟨t, rfl⟩ := h
    exact hnotp (ctrans_dvd X p t (Nat.pos_of_ne_zero (by rintro rfl; simp at hb)) hB)

end OMA.P512635

namespace OMA.P512635

variable {α : Type}

theorem pump_path {V : Type} (E : V → α → V → Prop) (w : ℤ → α) (v : ℤ → V)
    (hv : ∀ i, E (v i) (w i) (v (i + 1))) (a : ℤ) (c : ℕ) (hab : v a = v (a + c)) :
    ∀ i, E ((fun i => if i < a + c then v i else v (i - c)) i)
      ((fun i => if i < a + c then w i else w (i - c)) i)
      ((fun i => if i < a + c then v i else v (i - c)) (i + 1)) := by
  intro i
  simp only
  by_cases h1 : i + 1 < a + c
  · rw [if_pos (by omega), if_pos (by omega), if_pos h1]; exact hv i
  · by_cases h2 : i < a + c
    · have hi : i + 1 = a + c := by omega
      rw [if_pos h2, if_pos h2, if_neg h1, hi, show a + (c : ℤ) - c = a by ring, hab, ← hi]
      exact hv i
    · rw [if_neg h2, if_neg h2, if_neg h1, show i + 1 - c = i - c + 1 by ring]
      exact hv (i - c)

theorem sofic_prime [Finite α] (X : Set (ℤ → α)) (hC : CClosed X) (hS : SInv X)
    (hne : X.Nonempty) (h1 : CTrans X 1) (V : Type) [Fintype V] (E : V → α → V → Prop)
    (hE : ∀ x : ℤ → α, x ∈ X ↔ ∃ v : ℤ → V, ∀ i : ℤ, E (v i) (x i) (v (i + 1)))
    (p : ℕ) (hp : p.Prime) (hpV : Fintype.card V < p) : CTrans X p := by
  by_contra hnt
  obtain ⟨d, hd1, hdp, y0, hy0, -, -, m0, -, -, hP⟩ := banks X hC hS hne h1 p hp.pos hnt
  have hdp' : d = p := ((Nat.Prime.eq_one_or_self_of_dvd hp d hdp).resolve_left (by omega))
  subst hdp'
  set N := Fintype.card V
  obtain ⟨⟨J, w⟩, hJ, hw, hw0, hwJ⟩ := ctrans_large X hS h1 y0 hy0 y0 hy0 m0 m0 (2 * m0 + N + 2)
  simp only at hJ hw hw0 hwJ
  obtain ⟨v, hv⟩ := (hE w).mp hw
  let f : Fin (N + 1) → V := fun t => v ((m0 : ℤ) + 1 + t)
  obtain ⟨t1, t2, hne12, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [N])
  have key : ∀ s1 s2 : Fin (N + 1), s1 < s2 → f s1 = f s2 → False := by
    intro s1 s2 hlt hfs
    set a : ℤ := (m0 : ℤ) + 1 + s1
    set c : ℕ := (s2 : ℕ) - s1
    have hc0 : 0 < c := by simp only [c]; have := Fin.lt_def.mp hlt; omega
    have hcN : c ≤ N := by simp only [c]; have := s2.2; omega
    have hac : a + c = (m0 : ℤ) + 1 + s2 := by
      simp only [a, c]; have := Fin.lt_def.mp hlt; push_cast [Nat.cast_sub this.le]; ring
    have hab : v a = v (a + c) := by rw [hac]; exact hfs
    let w' : ℤ → α := fun i => if i < a + c then w i else w (i - c)
    have hw'X : w' ∈ X := (hE w').mpr ⟨_, pump_path E w v hv a c hab⟩
    have hw'0 : Agr m0 w' y0 := by
      intro i hi
      simp only [w']
      rw [if_pos (by omega)]
      exact hw0 i hi
    have hw'J : Agr m0 (sh ((J + c : ℕ) : ℤ) w') y0 := by
      intro i hi
      simp only [sh, w']
      have hs2 := s2.2
      rw [if_neg (by push_cast; omega)]
      have := hwJ i hi
      simp only [sh] at this
      rw [← this]; congr 1; push_cast; ring
    have d1 := hP w hw J hw0 hwJ
    have d2 := hP w' hw'X (J + c) hw'0 hw'J
    have : (d : ℤ) ∣ (c : ℤ) := by
      have := dvd_sub d2 d1
      push_cast at this
      rwa [add_sub_cancel_left] at this
    have := Int.le_of_dvd (by exact_mod_cast hc0) this
    omega
  rcases lt_or_gt_of_ne hne12 with h | h
  · exact key t1 t2 h hf
  · exact key t2 t1 h hf.symm

end OMA.P512635

namespace OMA.P512635

variable {α : Type}

def OC (x : ℤ → α) : Set (ℤ → α) := {y | ∀ m : ℕ, ∃ j : ℤ, Agr m (sh j x) y}

theorem oc_sh_mem (x : ℤ → α) (j : ℤ) : sh j x ∈ OC x := fun _ => ⟨j, agr_refl _ _⟩

theorem oc_mem (x : ℤ → α) : x ∈ OC x := by
  have := oc_sh_mem x 0; rwa [sh_zero] at this

theorem oc_closed (x : ℤ → α) : CClosed (OC x) := by
  intro y hy m
  obtain ⟨z, hz, hzy⟩ := hy m
  obtain ⟨j, hj⟩ := hz m
  exact ⟨j, agr_trans hj hzy⟩

theorem oc_sinv (x : ℤ → α) : SInv (OC x) := by
  intro c y hy m
  obtain ⟨j, hj⟩ := hy (m + c.natAbs)
  refine ⟨c + j, ?_⟩
  have := agr_sh c hj
  rwa [sh_sh] at this

theorem oc_trans (x : ℤ → α) (n : ℕ) (hn : 0 < n)
    (hA : ∀ j : ℤ, ∀ m : ℕ, ∃ j' : ℤ, ∃ L : ℕ, 0 < L ∧ Nat.Coprime n L ∧
      ∀ t : ℤ, ∀ i : ℤ, i.natAbs ≤ m → x (j' + t * L + i) = x (j + i)) :
    CTrans (OC x) n := by
  intro y1 hy1 y2 hy2 m
  obtain ⟨j1, hj1⟩ := hy1 m
  obtain ⟨j2, hj2⟩ := hy2 m
  obtain ⟨j1', L1, hL1, hc1, hp1⟩ := hA j1 m
  obtain ⟨j2', L2, hL2, hc2, hp2⟩ := hA j2 m
  set L := L1 * L2
  have hcop : Nat.Coprime n L := Nat.Coprime.mul_right hc1 hc2
  have hbez := Nat.gcd_eq_gcd_ab n L
  rw [hcop, Nat.cast_one] at hbez
  set A := Nat.gcdA n L
  set B := Nat.gcdB n L
  set D : ℤ := j2' - j1'
  set k0 : ℤ := D * A
  set kk : ℤ := k0 + L * (k0.natAbs + 1)
  have hLpos : (0 : ℤ) < L := by exact_mod_cast Nat.mul_pos hL1 hL2
  have hkk : 0 < kk := by
    have h1 : -k0 ≤ (k0.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact neg_le_abs k0
    have h2 : (1 : ℤ) ≤ L := hLpos
    have h3 : (0 : ℤ) ≤ k0.natAbs := Int.natCast_nonneg _
    simp only [kk]
    nlinarith
  set t : ℤ := n * (k0.natAbs + 1) - D * B
  have hkn : kk * n = D + t * L := by
    have e : D = D * (n * A + L * B) := by rw [← hbez, mul_one]
    simp only [kk, t, k0]
    linear_combination (-1 : ℤ) * e
  refine ⟨kk.toNat, by omega, sh j1' x, oc_sh_mem x j1', ?_, ?_⟩
  · intro i hi
    have := hp1 0 i hi
    simp only [zero_mul, add_zero] at this
    simp only [sh]
    rw [add_comm i j1', this, add_comm]
    exact hj1 i hi
  · intro i hi
    have := hp2 (t * L1) i hi
    simp only [sh]
    have e : i + ((kk.toNat * n : ℕ) : ℤ) + j1' = j2' + t * L1 * L2 + i := by
      push_cast
      rw [Int.toNat_of_nonneg hkk.le, hkn]
      simp only [D, L]; push_cast; ring
    rw [e, this, add_comm]
    exact hj2 i hi

theorem oc_not (x : ℤ → α) (q : ℕ) (hq : 2 ≤ q) (M : ℕ)
    (hB : ∀ j j' : ℤ, Agr M (sh j x) (sh j' x) → (q : ℤ) ∣ j' - j) : ¬ CTrans (OC x) q := by
  intro h
  obtain ⟨k, hk, z, hz, h0, h1⟩ := h x (oc_mem x) (sh 1 x) (oc_sh_mem x 1) M
  obtain ⟨j, hj⟩ := hz (M + k * q)
  have a1 : Agr M (sh j x) (sh 0 x) := by
    rw [sh_zero]; exact agr_trans (agr_mono (by omega) hj) h0
  have a2 : Agr M (sh (((k * q : ℕ) : ℤ) + j) x) (sh 1 x) := by
    have := agr_sh ((k * q : ℕ) : ℤ) (m := M) (y := sh j x) (z := z)
      (by rw [Int.natAbs_natCast]; exact hj)
    rw [sh_sh] at this
    exact agr_trans this h1
  have d1 := hB _ _ a1
  have d2 := hB _ _ a2
  have d3 : (q : ℤ) ∣ ((k * q : ℕ) : ℤ) := by push_cast; exact dvd_mul_left _ _
  have d4 : (q : ℤ) ∣ 1 := by
    have := dvd_sub (dvd_add d2 d3) d1
    rwa [show (1 - (((k * q : ℕ) : ℤ) + j)) + ((k * q : ℕ) : ℤ) - (0 - j) = 1 by ring] at this
  have := Int.le_of_dvd one_pos d4
  omega

end OMA.P512635

namespace OMA.P512635

def per (D : ℕ) : ℤ → Bool := fun i => decide ((D : ℤ) ∣ i)

theorem per_shift (D : ℕ) (a t : ℤ) : per D (a + t * D) = per D a := by
  simp only [per]
  exact decide_eq_decide.mpr (dvd_add_left (dvd_mul_left _ _))

theorem per_B (D : ℕ) (hD : 0 < D) :
    ∀ j j' : ℤ, Agr D (sh j (per D)) (sh j' (per D)) → (D : ℤ) ∣ j' - j := by
  intro j j' h
  have hDz : (D : ℤ) ≠ 0 := by exact_mod_cast hD.ne'
  have hi0 : 0 ≤ (-j) % (D : ℤ) := Int.emod_nonneg _ hDz
  have hiD : (-j) % (D : ℤ) < D := Int.emod_lt_of_pos _ (by exact_mod_cast hD)
  have := h ((-j) % (D : ℤ)) (by omega)
  simp only [sh, per, decide_eq_decide] at this
  have h1 : (D : ℤ) ∣ (-j) % (D : ℤ) + j := by
    have e : (-j) % (D : ℤ) + j = -((D : ℤ) * ((-j) / D)) := by
      rw [Int.emod_def]; ring
    rw [e]; exact (dvd_neg).mpr (dvd_mul_right _ _)
  have h2 := this.mp h1
  have := dvd_sub h2 h1
  rwa [show (-j) % (D : ℤ) + j' - ((-j) % (D : ℤ) + j) = j' - j by ring] at this

theorem per_T (D : ℕ) (hD : 0 < D) (n : ℕ) (hn : 0 < n) :
    CTrans (OC (per D)) n ↔ Nat.Coprime n D := by
  constructor
  · intro h
    by_contra hnc
    have hp : (Nat.minFac (Nat.gcd n D)).Prime := Nat.minFac_prime hnc
    set p := Nat.minFac (Nat.gcd n D)
    have hpn : p ∣ n := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left n D)
    have hpD : p ∣ D := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right n D)
    apply oc_not (per D) p hp.two_le D (fun j j' hj => dvd_trans
      (Int.natCast_dvd_natCast.mpr hpD) (per_B D hD j j' hj))
    obtain ⟨t, ht⟩ := hpn
    rw [ht] at h
    exact ctrans_dvd _ p t (Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at ht; omega)) h
  · intro hc
    apply oc_trans (per D) n hn
    intro j m
    refine ⟨j, D, hD, hc, fun t i _ => ?_⟩
    rw [show j + t * D + i = (j + i) + t * D by ring, per_shift]

theorem per_rep (D : ℕ) (hD : 0 < D) (y : ℤ → Bool) (hy : y ∈ OC (per D)) :
    ∃ c : ℤ, y = sh c (per D) := by
  obtain ⟨j0, hj0⟩ := hy D
  refine ⟨j0, funext fun i => ?_⟩
  obtain ⟨ji, hji⟩ := hy (D + i.natAbs)
  have hd := per_B D hD ji j0 (agr_trans (agr_mono (by omega) hji) (agr_symm hj0))
  obtain ⟨t, ht⟩ := hd
  rw [← hji i (by omega)]
  simp only [sh]
  rw [show i + j0 = (i + ji) + t * D by linarith [ht], per_shift]

theorem per_sofic (D : ℕ) (hD : 0 < D) : ∀ y : ℤ → Bool, y ∈ OC (per D) ↔
    ∃ v : ℤ → ZMod D, ∀ i : ℤ, (v (i + 1) = v i + 1 ∧ y i = decide (v i = 0)) := by
  have hz : ∀ a : ℤ, per D a = decide (((a : ℤ) : ZMod D) = 0) := by
    intro a; simp only [per]
    exact decide_eq_decide.mpr (ZMod.intCast_zmod_eq_zero_iff_dvd a D).symm
  intro y
  constructor
  · intro hy
    obtain ⟨c, rfl⟩ := per_rep D hD y hy
    refine ⟨fun i => ((i + c : ℤ) : ZMod D), fun i => ⟨?_, ?_⟩⟩
    · push_cast; ring
    · simp only [sh]; rw [hz]
  · rintro ⟨v, hv⟩
    have hvi : ∀ i : ℤ, v i = v 0 + (i : ZMod D) := by
      intro i
      induction i using Int.induction_on with
      | zero => simp
      | succ i ih => rw [(hv i).1, ih]; push_cast; ring
      | pred i ih =>
        push_cast at ih
        have := (hv (-(i : ℤ) - 1)).1
        rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring, ih] at this
        push_cast
        linear_combination -this
    have : NeZero D := ⟨hD.ne'⟩
    have hc : (((v 0).val : ℤ) : ZMod D) = v 0 := by
      push_cast; exact ZMod.natCast_zmod_val (v 0)
    have : y = sh ((v 0).val : ℤ) (per D) := by
      funext i
      rw [(hv i).2, hvi i]
      simp only [sh]
      rw [hz]; push_cast
      rw [ZMod.natCast_zmod_val (v 0), add_comm]
    rw [this]; exact oc_sh_mem _ _

def TF : Set (ℤ → Bool) := {y | ∀ i, y i = y 0}

theorem tf_closed : CClosed TF := by
  intro y hy i
  obtain ⟨z, hz, h⟩ := hy i.natAbs
  rw [← h i le_rfl, ← h 0 (by simp), hz i]

theorem tf_sinv : SInv TF := by
  intro c y hy i
  simp only [sh]
  rw [hy (i + c), hy (0 + c)]

theorem tf_not (n : ℕ) : ¬ CTrans TF n := by
  intro h
  obtain ⟨k, -, z, hz, h0, h1⟩ := h (fun _ => false) (fun _ => rfl) (fun _ => true) (fun _ => rfl) 0
  have a := h0 0 le_rfl
  have b := h1 0 le_rfl
  simp only [sh] at a b
  rw [hz] at b
  rw [a] at b
  exact Bool.false_ne_true b

theorem tf_sofic : ∀ y : ℤ → Bool, y ∈ TF ↔
    ∃ v : ℤ → Bool, ∀ i : ℤ, (y i = v i ∧ v (i + 1) = v i) := by
  intro y
  constructor
  · intro hy
    exact ⟨y, fun i => ⟨rfl, by rw [hy (i + 1), hy i]⟩⟩
  · rintro ⟨v, hv⟩
    have hvi : ∀ i : ℤ, v i = v 0 := by
      intro i
      induction i using Int.induction_on with
      | zero => rfl
      | succ i ih => rw [(hv i).2, ih]
      | pred i ih =>
        have := (hv (-(i : ℤ) - 1)).2
        rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring, ih] at this
        exact this.symm
    intro i
    rw [(hv i).1, (hv 0).1, hvi i]

end OMA.P512635

namespace OMA.P512635

noncomputable def qs (Q : Set ℕ) (k : ℕ) : ℕ := Nat.nth (fun q => q ∈ Q) k

noncomputable def Pk (Q : Set ℕ) (K : ℕ) : ℕ := ∏ k ∈ Finset.range K, qs Q k

noncomputable def tx (Q : Set ℕ) (i : ℤ) : Bool :=
  if i = 0 then false else decide (Odd (sInf {K : ℕ | ¬ ((Pk Q K : ℕ) : ℤ) ∣ i}))

section toep

variable (Q : Set ℕ) (hQ : ∀ q ∈ Q, q.Prime) (hinf : Q.Infinite)

include hinf in
theorem qs_mem (k : ℕ) : qs Q k ∈ Q := Nat.nth_mem_of_infinite hinf k

include hQ hinf in
theorem qs_two (k : ℕ) : 2 ≤ qs Q k := (hQ _ (qs_mem Q hinf k)).two_le

theorem Pk_succ (K : ℕ) : Pk Q (K + 1) = Pk Q K * qs Q K := Finset.prod_range_succ _ _

include hQ hinf in
theorem Pk_ge (K : ℕ) : 2 ^ K ≤ Pk Q K := by
  induction K with
  | zero => simp [Pk]
  | succ K ih => rw [Pk_succ, pow_succ]; exact Nat.mul_le_mul ih (qs_two Q hQ hinf K)

include hQ hinf in
theorem Pk_pos (K : ℕ) : 0 < Pk Q K := lt_of_lt_of_le (by positivity) (Pk_ge Q hQ hinf K)

theorem Pk_dvd {a b : ℕ} (h : a ≤ b) : Pk Q a ∣ Pk Q b :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.mpr h)

theorem Pk_dvdZ {a b : ℕ} (h : a ≤ b) : ((Pk Q a : ℕ) : ℤ) ∣ ((Pk Q b : ℕ) : ℤ) :=
  Int.natCast_dvd_natCast.mpr (Pk_dvd Q h)

include hQ hinf in
theorem Pk_not_dvd_succ (K : ℕ) : ¬ ((Pk Q (K + 1) : ℕ) : ℤ) ∣ ((Pk Q K : ℕ) : ℤ) := by
  intro h
  have h1 := Int.le_of_dvd (by exact_mod_cast Pk_pos Q hQ hinf K) h
  rw [Pk_succ] at h1
  have h2 := qs_two Q hQ hinf K
  have h3 := Pk_pos Q hQ hinf K
  have : Pk Q K * 2 ≤ Pk Q K * qs Q K := Nat.mul_le_mul_left _ h2
  have : ((Pk Q K * qs Q K : ℕ) : ℤ) ≤ Pk Q K := h1
  push_cast at this
  nlinarith

theorem lev_eq (i : ℤ) (l : ℕ) (h1 : ¬ ((Pk Q l : ℕ) : ℤ) ∣ i)
    (h2 : ∀ l' < l, ((Pk Q l' : ℕ) : ℤ) ∣ i) :
    sInf {K : ℕ | ¬ ((Pk Q K : ℕ) : ℤ) ∣ i} = l := by
  apply le_antisymm (Nat.sInf_le h1)
  by_contra hlt
  push Not at hlt
  have hm : sInf {K : ℕ | ¬ ((Pk Q K : ℕ) : ℤ) ∣ i} ∈ {K : ℕ | ¬ ((Pk Q K : ℕ) : ℤ) ∣ i} :=
    Nat.sInf_mem ⟨l, h1⟩
  exact hm (h2 _ hlt)

theorem tx_val (i : ℤ) (l : ℕ) (h1 : ¬ ((Pk Q l : ℕ) : ℤ) ∣ i)
    (h2 : ∀ l' < l, ((Pk Q l' : ℕ) : ℤ) ∣ i) : tx Q i = decide (Odd l) := by
  have hi : i ≠ 0 := by rintro rfl; exact h1 (dvd_zero _)
  simp only [tx, if_neg hi]
  rw [lev_eq Q i l h1 h2]

theorem tx_periodic (K : ℕ) (i t : ℤ) (h : ¬ ((Pk Q K : ℕ) : ℤ) ∣ i) :
    tx Q (i + t * Pk Q K) = tx Q i := by
  set l := sInf {K : ℕ | ¬ ((Pk Q K : ℕ) : ℤ) ∣ i}
  have hl1m : l ∈ {K : ℕ | ¬ ((Pk Q K : ℕ) : ℤ) ∣ i} := Nat.sInf_mem ⟨K, h⟩
  have hl1 : ¬ ((Pk Q l : ℕ) : ℤ) ∣ i := hl1m
  have hlK : l ≤ K := Nat.sInf_le h
  have hl2 : ∀ l' < l, ((Pk Q l' : ℕ) : ℤ) ∣ i := by
    intro l' hl'
    by_contra hc
    exact absurd (Nat.sInf_le hc) (not_le.mpr hl')
  have hiff : ∀ l' ≤ K, (((Pk Q l' : ℕ) : ℤ) ∣ i + t * Pk Q K ↔ ((Pk Q l' : ℕ) : ℤ) ∣ i) :=
    fun l' hl' => dvd_add_left (dvd_mul_of_dvd_right (Pk_dvdZ Q hl') _)
  rw [tx_val Q i l hl1 hl2, tx_val Q _ l (by rwa [hiff l hlK])
    (fun l' hl' => (hiff l' (by omega)).mpr (hl2 l' hl'))]

include hQ hinf in
theorem tx_B (k : ℕ) : ∀ j j' : ℤ, Agr (Pk Q (k + 2)) (sh j (tx Q)) (sh j' (tx Q)) →
    ((qs Q k : ℕ) : ℤ) ∣ j' - j := by
  intro j j' hag
  by_contra hnd
  set r := j' - j
  have hr : ¬ ((Pk Q (k + 1) : ℕ) : ℤ) ∣ r := by
    intro h; apply hnd; refine dvd_trans ?_ h
    rw [Pk_succ]; push_cast; exact dvd_mul_left _ _
  set l := sInf {K : ℕ | ¬ ((Pk Q K : ℕ) : ℤ) ∣ r}
  have hl1m : l ∈ {K : ℕ | ¬ ((Pk Q K : ℕ) : ℤ) ∣ r} := Nat.sInf_mem ⟨k + 1, hr⟩
  have hl1 : ¬ ((Pk Q l : ℕ) : ℤ) ∣ r := hl1m
  have hlK : l ≤ k + 1 := Nat.sInf_le hr
  have hl2 : ∀ l' < l, ((Pk Q l' : ℕ) : ℤ) ∣ r := by
    intro l' hl'
    by_contra hc
    exact absurd (Nat.sInf_le hc) (not_le.mpr hl')
  set P : ℤ := ((Pk Q l : ℕ) : ℤ)
  set p : ℤ := P - r
  have hp1 : ¬ P ∣ p := by
    intro h; apply hl1; have := dvd_sub (dvd_refl P) h
    rwa [show P - p = r by simp only [p]; ring] at this
  have hp2 : ∀ l' < l, ((Pk Q l' : ℕ) : ℤ) ∣ p :=
    fun l' hl' => dvd_sub (Pk_dvdZ Q hl'.le) (hl2 l' hl')
  have hv1 : tx Q p = decide (Odd l) := tx_val Q p l hp1 hp2
  have hv2 : tx Q (p + r) = decide (Odd (l + 1)) := by
    rw [show p + r = P by simp only [p]; ring]
    exact tx_val Q P (l + 1) (Pk_not_dvd_succ Q hQ hinf l)
      (fun l' hl' => Pk_dvdZ Q (by omega))
  set M : ℤ := ((Pk Q (k + 2) : ℕ) : ℤ)
  have hMdef : M = ((Pk Q (k + 2) : ℕ) : ℤ) := rfl
  have hMpos : 0 < M := by rw [hMdef]; exact Int.natCast_pos.mpr (Pk_pos Q hQ hinf (k + 2))
  set i := (p - j) % M
  have hi0 : 0 ≤ i := Int.emod_nonneg _ hMpos.ne'
  have hiM : i < M := Int.emod_lt_of_pos _ hMpos
  have hji : j + i = p + (-((p - j) / M)) * M := by
    simp only [i]; rw [Int.emod_def]; ring
  have e1 : tx Q (j + i) = tx Q p := by
    rw [hji]
    apply tx_periodic Q (k + 2)
    intro h; exact hp1 (dvd_trans (Pk_dvdZ Q (by omega)) h)
  have e2 : tx Q (j' + i) = tx Q (p + r) := by
    have hrdef : r = j' - j := rfl
    rw [show j' + i = (p + r) + (-((p - j) / M)) * M by linarith]
    apply tx_periodic Q (k + 2)
    intro h
    exact Pk_not_dvd_succ Q hQ hinf l (by
      rw [show p + r = P by simp only [p]; ring] at h
      exact dvd_trans (Pk_dvdZ Q (by omega)) h)
  have := hag i (by omega)
  simp only [sh] at this
  rw [add_comm i j, add_comm i j', e1, e2, hv1, hv2] at this
  have h3 := decide_eq_decide.mp this
  rw [Nat.odd_add_one] at h3
  exact (not_iff_self h3.symm).elim

end toep

end OMA.P512635

namespace OMA.P512635

section toep2

variable (Q : Set ℕ) (hQ : ∀ q ∈ Q, q.Prime) (hinf : Q.Infinite)

include hQ hinf in
theorem tx_A (n : ℕ) (hn : ∀ q ∈ Q, ¬ q ∣ n) : ∀ j : ℤ, ∀ m : ℕ, ∃ j' : ℤ, ∃ L : ℕ, 0 < L ∧
    Nat.Coprime n L ∧ ∀ t i : ℤ, i.natAbs ≤ m → tx Q (j' + t * L + i) = tx Q (j + i) := by
  intro j m
  set K := j.natAbs + m + 1
  have hK : j.natAbs + m < Pk Q K :=
    lt_of_lt_of_le (lt_of_lt_of_le (by omega) (Nat.lt_two_pow_self).le) (Pk_ge Q hQ hinf K)
  obtain ⟨K', hK'1, hK'2, hK'3⟩ : ∃ K', K ≤ K' ∧ K' ≤ K + 1 ∧ ¬ Odd (K' + 1) := by
    by_cases ho : Odd (K + 1)
    · refine ⟨K + 1, by omega, le_rfl, ?_⟩
      rw [Nat.odd_add_one]; exact not_not.mpr ho
    · exact ⟨K, le_rfl, by omega, ho⟩
  have hval : tx Q (Pk Q K') = false := by
    rw [tx_val Q _ (K' + 1) (Pk_not_dvd_succ Q hQ hinf K') (fun l' hl' => Pk_dvdZ Q (by omega))]
    simp [hK'3]
  obtain ⟨c, hc⟩ := Pk_dvd Q hK'1
  obtain ⟨c2, hc2⟩ := Pk_dvd Q (show K ≤ K + 2 by omega)
  refine ⟨j + Pk Q K', Pk Q (K + 2), Pk_pos Q hQ hinf _, ?_, ?_⟩
  · show Nat.Coprime n (∏ k ∈ Finset.range (K + 2), qs Q k)
    apply Nat.Coprime.prod_right
    intro k _
    exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd (hQ _ (qs_mem Q hinf k))).mpr
      (hn _ (qs_mem Q hinf k)))
  · intro t i hi
    by_cases h0 : j + i = 0
    · rw [show j + ((Pk Q K' : ℕ) : ℤ) + t * ((Pk Q (K + 2) : ℕ) : ℤ) + i =
          ((Pk Q K' : ℕ) : ℤ) + t * ((Pk Q (K + 2) : ℕ) : ℤ) by linarith]
      rw [tx_periodic Q (K + 2) _ t (fun h => Pk_not_dvd_succ Q hQ hinf K'
        (dvd_trans (Pk_dvdZ Q (by omega)) h)), hval, h0]
      simp [tx]
    · have hnd : ¬ ((Pk Q K : ℕ) : ℤ) ∣ j + i := by
        intro h
        have h1 := Int.natCast_dvd.mp h
        have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr h0) h1
        have h3 := Int.natAbs_add_le j i
        omega
      rw [show j + ((Pk Q K' : ℕ) : ℤ) + t * ((Pk Q (K + 2) : ℕ) : ℤ) + i =
          (j + i) + ((c : ℤ) + t * c2) * ((Pk Q K : ℕ) : ℤ) by rw [hc, hc2]; push_cast; ring]
      exact tx_periodic Q K _ _ hnd

include hQ hinf in
theorem tx_T (n : ℕ) (hn0 : 0 < n) : CTrans (OC (tx Q)) n ↔ ∀ q ∈ Q, ¬ q ∣ n := by
  constructor
  · intro h q hq hqn
    have hr : q ∈ Set.range (qs Q) := by
      have e : Set.range (qs Q) = Q := Nat.range_nth_of_infinite hinf
      rw [e]; exact hq
    obtain ⟨k, rfl⟩ := hr
    apply oc_not (tx Q) (qs Q k) (qs_two Q hQ hinf k) (Pk Q (k + 2)) (tx_B Q hQ hinf k)
    obtain ⟨t, ht⟩ := hqn
    rw [ht] at h
    exact ctrans_dvd _ _ t (Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at ht; omega)) h
  · intro h
    exact oc_trans (tx Q) n hn0 (tx_A Q hQ hinf n h)

end toep2

end OMA.P512635

namespace OMA.P512635

theorem nec_general {α : Type} [Fintype α] [TopologicalSpace α] [DiscreteTopology α]
    (X : Set (ℤ → α)) (hne : X.Nonempty) (hsub : IsSubshift X) :
    transitivePowers X = ∅ ∨
      ((∀ n ∈ transitivePowers X, 0 < n) ∧ 1 ∈ transitivePowers X ∧
        ∀ a b : ℕ, 0 < a → 0 < b →
          (a * b ∈ transitivePowers X ↔ a ∈ transitivePowers X ∧ b ∈ transitivePowers X)) := by
  have hC : CClosed X := (closed_iff X).mp hsub.1
  have hS : SInv X := sinv_of X hsub.2
  have memT : ∀ n, n ∈ transitivePowers X ↔ 0 < n ∧ CTrans X n := fun n => trans_iff X n
  by_cases h1 : CTrans X 1
  · right
    refine ⟨fun n hn => ((memT n).mp hn).1, (memT 1).mpr ⟨one_pos, h1⟩, fun a b ha hb => ?_⟩
    rw [memT, memT, memT]
    constructor
    · rintro ⟨-, h⟩
      refine ⟨⟨ha, ctrans_dvd X a b hb h⟩, ⟨hb, ctrans_dvd X b a ha (by rwa [mul_comm])⟩⟩
    · rintro ⟨⟨-, hA⟩, ⟨-, hB⟩⟩
      exact ⟨Nat.mul_pos ha hb, ctrans_mul X hC hS hne h1 a b ha hb hA hB⟩
  · left
    ext n
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hn
    obtain ⟨hn0, h⟩ := (memT n).mp hn
    exact h1 (ctrans_dvd X 1 n hn0 (by rwa [one_mul]))

theorem smult (S : Set ℕ) (hpos : ∀ n ∈ S, 0 < n) (h1 : 1 ∈ S)
    (hm : ∀ a b : ℕ, 0 < a → 0 < b → (a * b ∈ S ↔ a ∈ S ∧ b ∈ S)) :
    ∀ n, n ∈ S ↔ 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ S := by
  intro n
  constructor
  · intro hn
    refine ⟨hpos n hn, fun p hp hpn => ?_⟩
    obtain ⟨t, rfl⟩ := hpn
    have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simpa using hpos _ hn)
    exact ((hm p t hp.pos ht).mp hn).1
  · rintro ⟨hn, h⟩
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn1 : n = 1
      · subst hn1; exact h1
      · have hp := Nat.minFac_prime hn1
        have hpd := Nat.minFac_dvd n
        obtain ⟨t, ht⟩ := hpd
        have htpos : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; omega)
        have htlt : t < n := by
          rw [ht]
          have := hp.two_le
          nlinarith
        rw [ht]
        refine (hm _ t hp.pos htpos).mpr ⟨h _ hp (Nat.minFac_dvd n), ih t htlt htpos ?_⟩
        intro p hp' hpt
        exact h p hp' (by rw [ht]; exact dvd_mul_of_dvd_right hpt _)

theorem real_of (S : Set ℕ) (Q : Set ℕ) (x : ℤ → Bool)
    (hT : ∀ n, 0 < n → (CTrans (OC x) n ↔ ∀ q ∈ Q, ¬ q ∣ n))
    (hS : ∀ n, n ∈ S ↔ 0 < n ∧ ∀ q ∈ Q, ¬ q ∣ n) :
    ∃ (α : Type) (_ : Fintype α) (_ : TopologicalSpace α) (_ : DiscreteTopology α)
      (X : Set (ℤ → α)), X.Nonempty ∧ IsSubshift X ∧ transitivePowers X = S := by
  refine ⟨Bool, inferInstance, inferInstance, inferInstance, OC x, ⟨x, oc_mem x⟩,
    ⟨(closed_iff _).mpr (oc_closed x), shift_of_sinv _ (oc_sinv x)⟩, ?_⟩
  ext n
  show IsTransitivePower (OC x) n ↔ n ∈ S
  rw [trans_iff, hS]
  constructor
  · rintro ⟨hn, h⟩; exact ⟨hn, (hT n hn).mp h⟩
  · rintro ⟨hn, h⟩; exact ⟨hn, (hT n hn).mpr h⟩

theorem tf_sub : IsSubshift TF := ⟨(closed_iff _).mpr tf_closed, shift_of_sinv _ tf_sinv⟩

theorem tf_T : transitivePowers TF = ∅ := by
  ext n
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  exact tf_not n ((trans_iff TF n).mp h).2

theorem tf_ne : TF.Nonempty := ⟨fun _ => false, fun _ => rfl⟩

theorem part1 : ∀ S : Set ℕ,
      (∃ (α : Type) (_ : Fintype α) (_ : TopologicalSpace α) (_ : DiscreteTopology α)
         (X : Set (ℤ → α)), X.Nonempty ∧ IsSubshift X ∧ transitivePowers X = S) ↔
      (S = ∅ ∨
        ((∀ n ∈ S, 0 < n) ∧ 1 ∈ S ∧
          ∀ a b : ℕ, 0 < a → 0 < b → (a * b ∈ S ↔ a ∈ S ∧ b ∈ S))) := by
  intro S
  constructor
  · rintro ⟨α, _, _, _, X, hne, hsub, rfl⟩
    exact nec_general X hne hsub
  · rintro (rfl | ⟨hpos, h1, hm⟩)
    · exact ⟨Bool, inferInstance, inferInstance, inferInstance, TF, tf_ne, tf_sub, tf_T⟩
    · set Q : Set ℕ := {q | q.Prime ∧ q ∉ S}
      have hSQ : ∀ n, n ∈ S ↔ 0 < n ∧ ∀ q ∈ Q, ¬ q ∣ n := by
        intro n
        rw [smult S hpos h1 hm n]
        constructor
        · rintro ⟨hn, h⟩
          exact ⟨hn, fun q ⟨hq, hqS⟩ hqn => hqS (h q hq hqn)⟩
        · rintro ⟨hn, h⟩
          refine ⟨hn, fun p hp hpn => ?_⟩
          by_contra hpS
          exact h p ⟨hp, hpS⟩ hpn
      have hQp : ∀ q ∈ Q, q.Prime := fun q hq => hq.1
      by_cases hinf : Q.Infinite
      · exact real_of S Q (tx Q) (fun n hn => tx_T Q hQp hinf n hn) hSQ
      · have hfin : Q.Finite := Set.not_infinite.mp hinf
        set D := ∏ q ∈ hfin.toFinset, q
        have hD : 0 < D := Finset.prod_pos (fun q hq => (hQp q ((hfin.mem_toFinset).mp hq)).pos)
        refine real_of S Q (per D) (fun n hn => ?_) hSQ
        rw [per_T D hD n hn, Nat.coprime_prod_right_iff]
        constructor
        · intro h q hq
          have := h q (hfin.mem_toFinset.mpr hq)
          exact (Nat.Prime.coprime_iff_not_dvd (hQp q hq)).mp (Nat.coprime_comm.mp this)
        · intro h q hq
          have hq' := hfin.mem_toFinset.mp hq
          exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd (hQp q hq')).mpr (h q hq'))

theorem part2 : ∀ S : Set ℕ,
      (∃ (α : Type) (_ : Fintype α) (_ : TopologicalSpace α) (_ : DiscreteTopology α)
         (X : Set (ℤ → α)), X.Nonempty ∧ IsSubshift X ∧ IsSoficSubshift X ∧
         transitivePowers X = S) ↔
      (S = ∅ ∨ ∃ d : ℕ, 0 < d ∧ S = {n : ℕ | 0 < n ∧ Nat.Coprime n d}) := by
  intro S
  constructor
  · rintro ⟨α, _, _, _, X, hne, hsub, ⟨V, hV, E, hE⟩, rfl⟩
    classical
    rcases nec_general X hne hsub with h | ⟨hpos, h1, hm⟩
    · left; exact h
    right
    have hC : CClosed X := (closed_iff X).mp hsub.1
    have hS : SInv X := sinv_of X hsub.2
    have hc1 : CTrans X 1 := ((trans_iff X 1).mp h1).2
    set T := transitivePowers X
    set N := Fintype.card V
    have hbig : ∀ p : ℕ, p.Prime → N < p → p ∈ T := fun p hp hpN =>
      (trans_iff X p).mpr ⟨hp.pos, sofic_prime X hC hS hne hc1 V E hE p hp hpN⟩
    set F := (Finset.range (N + 1)).filter (fun p => p.Prime ∧ p ∉ T)
    refine ⟨∏ p ∈ F, p, Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.1.pos), ?_⟩
    ext n
    rw [smult T hpos h1 hm n]
    simp only [Set.mem_ofPred_eq]
    rw [Nat.coprime_prod_right_iff]
    constructor
    · rintro ⟨hn, h⟩
      refine ⟨hn, fun p hp => ?_⟩
      obtain ⟨-, hpp, hpT⟩ := Finset.mem_filter.mp hp
      exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hpp).mpr (fun hpn => hpT (h p hpp hpn)))
    · rintro ⟨hn, h⟩
      refine ⟨hn, fun p hp hpn => ?_⟩
      by_cases hpN : N < p
      · exact hbig p hp hpN
      · by_contra hpT
        have hpF : p ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hpT⟩
        exact (Nat.Prime.coprime_iff_not_dvd hp).mp (Nat.coprime_comm.mp (h p hpF)) hpn
  · rintro (rfl | ⟨d, hd, rfl⟩)
    · refine ⟨Bool, inferInstance, inferInstance, inferInstance, TF, tf_ne, tf_sub,
        ⟨Bool, inferInstance, fun v a w => a = v ∧ w = v, tf_sofic⟩, tf_T⟩
    · have : NeZero d := ⟨hd.ne'⟩
      refine ⟨Bool, inferInstance, inferInstance, inferInstance, OC (per d), ⟨_, oc_mem _⟩,
        ⟨(closed_iff _).mpr (oc_closed _), shift_of_sinv _ (oc_sinv _)⟩,
        ⟨ZMod d, inferInstance, fun v a w => w = v + 1 ∧ a = decide (v = 0), per_sofic d hd⟩, ?_⟩
      ext n
      show IsTransitivePower (OC (per d)) n ↔ 0 < n ∧ Nat.Coprime n d
      rw [trans_iff]
      constructor
      · rintro ⟨hn, h⟩; exact ⟨hn, (per_T d hd n hn).mp h⟩
      · rintro ⟨hn, h⟩; exact ⟨hn, (per_T d hd n hn).mpr h⟩

end OMA.P512635

theorem OMA.solution : type_of% @OMA.S_mo_512635.main :=
  ⟨OMA.P512635.part1, OMA.P512635.part2⟩
