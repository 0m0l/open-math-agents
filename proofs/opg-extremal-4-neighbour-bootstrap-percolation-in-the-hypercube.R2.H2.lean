import OMAReductions.R_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube_R2

namespace HypercubeH2

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

/-! ### Section 1: Hypercube Percolation and Rank Functions -/

def flipBit {d : ℕ} (v : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun j => if j = i then !v j else v j

lemma flipBit_self {d : ℕ} (v : Fin d → Bool) (i : Fin d) :
    flipBit (flipBit v i) i = v := by
  funext j
  simp only [flipBit]
  split_ifs <;> simp

lemma flipBit_ne {d : ℕ} (v : Fin d → Bool) (i : Fin d) :
    flipBit v i ≠ v := by
  intro h
  have := congrFun h i
  simp [flipBit] at this

lemma flipBit_injective {d : ℕ} (v : Fin d → Bool) :
    Function.Injective (flipBit v) := by
  intro i j h
  by_contra hij
  have := congrFun h i
  simp [flipBit, hij] at this

lemma diffOne_iff_exists_flipBit {d : ℕ} (u v : Fin d → Bool) :
    DiffOne u v ↔ ∃ i : Fin d, v = flipBit u i := by
  constructor
  · rintro ⟨i, hi, hj⟩
    refine ⟨i, ?_⟩
    funext j
    simp only [flipBit]
    split_ifs with hji
    · subst hji
      cases h1 : u j <;> cases h2 : v j <;> simp_all
    · exact (hj j hji).symm
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_, ?_⟩
    · simp [flipBit]
    · intro j hji
      simp [flipBit, hji]

lemma ncard_diffOne_eq {d : ℕ} (v : Fin d → Bool) (P : (Fin d → Bool) → Prop)
    [DecidablePred P] :
    {w : Fin d → Bool | DiffOne v w ∧ P w}.ncard =
      (Finset.univ.filter (fun i : Fin d => P (flipBit v i))).card := by
  have heq : {w : Fin d → Bool | DiffOne v w ∧ P w} =
      (flipBit v) '' ((Finset.univ.filter (fun i : Fin d => P (flipBit v i)) : Finset (Fin d)) : Set (Fin d)) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and, diffOne_iff_exists_flipBit]
    constructor
    · rintro ⟨⟨i, rfl⟩, hw⟩
      exact ⟨i, hw, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, hi⟩
  rw [heq, Set.ncard_image_of_injective _ (flipBit_injective v), Set.ncard_coe_finset]

noncomputable def percStep (d r : ℕ) (A : Set (Fin d → Bool)) : Set (Fin d → Bool) :=
  A ∪ {v : Fin d → Bool | r ≤ {w : Fin d → Bool | DiffOne v w ∧ w ∈ A}.ncard}

noncomputable def percIter (d r : ℕ) (S : Set (Fin d → Bool)) : ℕ → Set (Fin d → Bool)
  | 0 => S
  | n + 1 => percStep d r (percIter d r S n)

lemma percIter_mono {d r : ℕ} {S : Set (Fin d → Bool)} :
    Monotone (percIter d r S) := by
  apply monotone_nat_of_le_succ
  intro n
  exact Set.subset_union_left

def PercolatesH (d r : ℕ) (S : Set (Fin d → Bool)) : Prop :=
  ∀ v : Fin d → Bool, ∃ n : ℕ, v ∈ percIter d r S n

def ClosedH (d r : ℕ) (C : Set (Fin d → Bool)) : Prop :=
  ∀ v : Fin d → Bool, r ≤ {w : Fin d → Bool | DiffOne v w ∧ w ∈ C}.ncard → v ∈ C

lemma percIter_subset_of_closed {d r : ℕ} {S C : Set (Fin d → Bool)}
    (hSC : S ⊆ C) (hC : ClosedH d r C) : ∀ n, percIter d r S n ⊆ C
  | 0 => hSC
  | n + 1 => by
    intro v hv
    rcases hv with hv | hv
    · exact percIter_subset_of_closed hSC hC n hv
    · apply hC
      refine hv.trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
      intro w ⟨hd, hw⟩
      exact ⟨hd, percIter_subset_of_closed hSC hC n hw⟩

lemma closed_iUnion_percIter (d r : ℕ) (S : Set (Fin d → Bool)) :
    ClosedH d r (⋃ n, percIter d r S n) := by
  classical
  intro v hv
  let U := ⋃ n, percIter d r S n
  let N := {w : Fin d → Bool | DiffOne v w ∧ w ∈ U}
  have hfin : N.Finite := Set.toFinite N
  let t : (Fin d → Bool) → ℕ := fun w => if h : w ∈ U then Nat.find (Set.mem_iUnion.mp h) else 0
  let M : ℕ := Finset.univ.sup t
  have hsub : N ⊆ {w : Fin d → Bool | DiffOne v w ∧ w ∈ percIter d r S M} := by
    intro w ⟨hd, hw⟩
    refine ⟨hd, ?_⟩
    have hspec : w ∈ percIter d r S (t w) := by
      dsimp only [t]
      rw [dif_pos hw]
      exact Nat.find_spec (Set.mem_iUnion.mp hw)
    exact percIter_mono (Finset.le_sup (Finset.mem_univ w)) hspec
  have hcard : r ≤ {w : Fin d → Bool | DiffOne v w ∧ w ∈ percIter d r S M}.ncard :=
    hv.trans (Set.ncard_le_ncard hsub (Set.toFinite _))
  exact Set.mem_iUnion.mpr ⟨M + 1, Or.inr hcard⟩

theorem rank_of_percolates {d r : ℕ} {S : Set (Fin d → Bool)}
    (hP : PercolatesH d r S) :
    ∃ f : (Fin d → Bool) → ℕ, Function.Injective f ∧
      {v : Fin d → Bool | {w | DiffOne v w ∧ f w < f v}.ncard < r}.ncard ≤ S.ncard := by
  classical
  let e := Fintype.equivFin (Fin d → Bool)
  let B := Fintype.card (Fin d → Bool)
  have hB : 0 < B := Fintype.card_pos
  let t : (Fin d → Bool) → ℕ := fun v => Nat.find (hP v)
  let f : (Fin d → Bool) → ℕ := fun v => t v * B + (e v).val
  refine ⟨f, ?_, ?_⟩
  · intro u v huv
    have hu : (e u).val < B := (e u).isLt
    have hv : (e v).val < B := (e v).isLt
    have hmod : (e u).val = (e v).val := by
      have h1 : f u % B = (e u).val := by
        dsimp only [f]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu]
      have h2 : f v % B = (e v).val := by
        dsimp only [f]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv]
      rw [huv] at h1
      exact h1.symm.trans h2
    exact e.injective (Fin.ext hmod)
  · refine Set.ncard_le_ncard ?_ (Set.toFinite S)
    intro v hv
    by_contra hvS
    have ht0 : t v ≠ 0 := by
      intro h0
      have := Nat.find_spec (hP v)
      rw [show Nat.find (hP v) = 0 from h0] at this
      exact hvS this
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero ht0
    have hmem : v ∈ percIter d r S (n + 1) := by
      have hsp := Nat.find_spec (hP v)
      rwa [show Nat.find (hP v) = n + 1 from hn] at hsp
    have hnot : v ∉ percIter d r S n := by
      have hmin := Nat.find_min (hP v) (show n < t v by omega)
      exact hmin
    rcases hmem with hmem | hmem
    · exact hnot hmem
    · have hsub : {w : Fin d → Bool | DiffOne v w ∧ w ∈ percIter d r S n} ⊆
          {w : Fin d → Bool | DiffOne v w ∧ f w < f v} := by
        intro w ⟨hd, hw⟩
        refine ⟨hd, ?_⟩
        have htw : t w ≤ n := Nat.find_min' (hP w) hw
        have hew : (e w).val < B := (e w).isLt
        dsimp only [f]
        have h1 : t w * B + (e w).val < (t w + 1) * B := by
          rw [Nat.add_mul, Nat.one_mul]
          omega
        have h2 : (t w + 1) * B ≤ t v * B := Nat.mul_le_mul_right B (by omega)
        omega
      have hge : r ≤ {w : Fin d → Bool | DiffOne v w ∧ f w < f v}.ncard :=
        hmem.trans (Set.ncard_le_ncard hsub (Set.toFinite _))
      exact (not_lt.mpr hge) hv

theorem percolates_of_time {d r : ℕ} (hr : 1 ≤ r) {S : Set (Fin d → Bool)}
    (t : (Fin d → Bool) → ℕ)
    (ht : ∀ v : Fin d → Bool,
      (v ∈ S ∧ t v = 0) ∨
      r ≤ (Finset.univ.filter (fun i : Fin d => t (flipBit v i) < t v)).card) :
    PercolatesH d r S := by
  classical
  have hmain : ∀ m : ℕ, ∀ v : Fin d → Bool, t v ≤ m → v ∈ percIter d r S m := by
    intro m
    induction m with
    | zero =>
      intro v hvm
      have hv0 : t v = 0 := Nat.eq_zero_of_le_zero hvm
      rcases ht v with ⟨hvS, _⟩ | hcard
      · exact hvS
      · have hfilt : (Finset.univ.filter (fun i : Fin d => t (flipBit v i) < t v)) = ∅ := by
          ext i; simp [hv0]
        rw [hfilt, Finset.card_empty] at hcard
        omega
    | succ m ih =>
      intro v hvm
      rcases lt_or_eq_of_le hvm with hlt | heq
      · exact percIter_mono (Nat.le_succ m) (ih v (Nat.lt_succ_iff.mp hlt))
      · rcases ht v with ⟨hvS, _⟩ | hcard
        · exact percIter_mono (Nat.zero_le (m + 1)) hvS
        · right
          change r ≤ {w : Fin d → Bool | DiffOne v w ∧ w ∈ percIter d r S m}.ncard
          rw [ncard_diffOne_eq]
          refine hcard.trans (Finset.card_le_card ?_)
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact ih (flipBit v i) (by omega)
  intro v
  exact ⟨t v, hmain (t v) v le_rfl⟩

/-! ### Section 2: General Lifting Theorem (Lemma 2.2) -/

def joinVec {k m : ℕ} (x : Fin k → Bool) (u : Fin m → Bool) : Fin (k + m) → Bool :=
  fun i => if h : i.val < k then x ⟨i.val, h⟩ else u ⟨i.val - k, by omega⟩

def splitL {k m : ℕ} (v : Fin (k + m) → Bool) : Fin k → Bool :=
  fun i => v ⟨i.val, by omega⟩

def splitR {k m : ℕ} (v : Fin (k + m) → Bool) : Fin m → Bool :=
  fun j => v ⟨k + j.val, by omega⟩

lemma splitL_joinVec {k m : ℕ} (x : Fin k → Bool) (u : Fin m → Bool) :
    splitL (joinVec x u) = x := by
  funext i
  simp [splitL, joinVec, i.isLt]

lemma splitR_joinVec {k m : ℕ} (x : Fin k → Bool) (u : Fin m → Bool) :
    splitR (joinVec x u) = u := by
  funext j
  have h1 : ¬ (k + j.val < k) := by omega
  simp [splitR, joinVec, h1]

lemma joinVec_split {k m : ℕ} (v : Fin (k + m) → Bool) :
    joinVec (splitL v) (splitR v) = v := by
  funext i
  simp only [joinVec, splitL, splitR]
  split_ifs with h
  · rfl
  · congr 1; apply Fin.ext; dsimp; omega

def joinEquiv (k m : ℕ) : (Fin k → Bool) × (Fin m → Bool) ≃ (Fin (k + m) → Bool) where
  toFun p := joinVec p.1 p.2
  invFun v := (splitL v, splitR v)
  left_inv p := by simp [splitL_joinVec, splitR_joinVec]
  right_inv v := joinVec_split v

lemma flipBit_joinVec_left {k m : ℕ} (x : Fin k → Bool) (u : Fin m → Bool) (i : Fin k) :
    flipBit (joinVec x u) ⟨i.val, by omega⟩ = joinVec (flipBit x i) u := by
  funext a
  simp only [flipBit, joinVec]
  by_cases ha : a.val < k
  · simp only [ha, dite_true]
    have hiff : (a = ⟨i.val, by omega⟩) ↔ (⟨a.val, ha⟩ = i) := by
      constructor <;> intro h <;> apply Fin.ext <;> simpa using congrArg Fin.val h
    split_ifs <;> simp_all
  · have hne : a ≠ ⟨i.val, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [ha, hne]

lemma flipBit_joinVec_right {k m : ℕ} (x : Fin k → Bool) (u : Fin m → Bool) (j : Fin m) :
    flipBit (joinVec x u) ⟨k + j.val, by omega⟩ = joinVec x (flipBit u j) := by
  funext a
  simp only [flipBit, joinVec]
  by_cases ha : a.val < k
  · have hne : a ≠ ⟨k + j.val, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [ha, hne]
  · simp only [ha, dite_false]
    have hiff : (a = ⟨k + j.val, by omega⟩) ↔ (⟨a.val - k, by omega⟩ = j) := by
      constructor <;> intro h <;> apply Fin.ext
      · have := congrArg Fin.val h; dsimp at this ⊢; omega
      · have := congrArg Fin.val h; dsimp at this ⊢; omega
    split_ifs <;> simp_all

lemma ncard_diffOne_join_ge {k m : ℕ} (C : Set (Fin (k + m) → Bool))
    [DecidablePred (· ∈ C)]
    (x : Fin k → Bool) (u : Fin m → Bool) :
    (Finset.univ.filter (fun i : Fin k => joinVec (flipBit x i) u ∈ C)).card +
    (Finset.univ.filter (fun j : Fin m => joinVec x (flipBit u j) ∈ C)).card ≤
    {w : Fin (k + m) → Bool | DiffOne (joinVec x u) w ∧ w ∈ C}.ncard := by
  rw [ncard_diffOne_eq]
  let gL : Fin k → Fin (k + m) := fun i => ⟨i.val, by omega⟩
  let gR : Fin m → Fin (k + m) := fun j => ⟨k + j.val, by omega⟩
  have hgL : Function.Injective gL := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp only [gL] at this; exact this)
  have hgR : Function.Injective gR := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp only [gR] at this; omega)
  let A := (Finset.univ.filter (fun i : Fin k => joinVec (flipBit x i) u ∈ C)).image gL
  let B := (Finset.univ.filter (fun j : Fin m => joinVec x (flipBit u j) ∈ C)).image gR
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [A, B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rcases ha with ⟨i, _, rfl⟩
    rcases hb with ⟨j, _, hj⟩
    have := congrArg Fin.val hj
    dsimp only [gL, gR] at this
    omega
  have hsub : A ∪ B ⊆ Finset.univ.filter (fun a : Fin (k + m) => flipBit (joinVec x u) a ∈ C) := by
    intro a ha
    simp only [Finset.mem_union, A, B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at ha ⊢
    rcases ha with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · dsimp only [gL]
      rwa [flipBit_joinVec_left]
    · dsimp only [gR]
      rwa [flipBit_joinVec_right]
  calc
    (Finset.univ.filter (fun i : Fin k => joinVec (flipBit x i) u ∈ C)).card +
    (Finset.univ.filter (fun j : Fin m => joinVec x (flipBit u j) ∈ C)).card
        = A.card + B.card := by
          rw [Finset.card_image_of_injective _ hgL, Finset.card_image_of_injective _ hgR]
    _ = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (Finset.univ.filter (fun a : Fin (k + m) => flipBit (joinVec x u) a ∈ C)).card :=
        Finset.card_le_card hsub

def LiftWitness (k r : ℕ) (ell : (Fin k → Bool) → ℕ) (T : (Fin k → Bool) → ℕ → ℕ) : Prop :=
  ∀ x : Fin k → Bool,
    ell x ≤ r ∧
    (∀ j : ℕ, 1 ≤ j → j < r →
      (j ≤ ell x ∧ T x j = 0) ∨
      T x r ≤ T x j ∨
      r ≤ (Finset.univ.filter (fun i : Fin k => T (flipBit x i) j < T x j)).card) ∧
    ((ell x = r ∧ T x r = 0) ∨
      ∃ i : ℕ, i < r ∧ (i = 0 ∨ T x i < T x r) ∧
        r - i ≤ (Finset.univ.filter (fun b : Fin k => T (flipBit x b) r < T x r)).card)

theorem lift_percolates {k m r : ℕ}
    (ell : (Fin k → Bool) → ℕ)
    (T : (Fin k → Bool) → ℕ → ℕ)
    (hW : LiftWitness k r ell T)
    (S : ℕ → Set (Fin m → Bool))
    (hPerc : ∀ i : ℕ, 1 ≤ i → i ≤ r → PercolatesH m i (S i))
    (hMono : ∀ i j : ℕ, 1 ≤ i → i ≤ j → j < r → S i ⊆ S j) :
    PercolatesH (k + m) r
      {v : Fin (k + m) → Bool | 1 ≤ ell (splitL v) ∧ splitR v ∈ S (ell (splitL v))} := by
  classical
  let A : Set (Fin (k + m) → Bool) :=
    {v : Fin (k + m) → Bool | 1 ≤ ell (splitL v) ∧ splitR v ∈ S (ell (splitL v))}
  let Clos : Set (Fin (k + m) → Bool) := ⋃ n, percIter (k + m) r A n
  have hAC : A ⊆ Clos := fun v hv => Set.mem_iUnion.mpr ⟨0, hv⟩
  have hClos : ClosedH (k + m) r Clos := closed_iUnion_percIter (k + m) r A
  -- Helper: if x already has >= r - i completed neighbors in Clos and S_i^x ⊆ Clos (or i = 0),
  -- then the entire fiber V(Q_m)^x ⊆ Clos.
  have hfiber : ∀ x : Fin k → Bool, ∀ i : ℕ, i ≤ r →
      r - i ≤ (Finset.univ.filter (fun b : Fin k => ∀ u : Fin m → Bool, joinVec (flipBit x b) u ∈ Clos)).card →
      (1 ≤ i → ∀ u : Fin m → Bool, u ∈ S i → joinVec x u ∈ Clos) →
      ∀ u : Fin m → Bool, joinVec x u ∈ Clos := by
    intro x i hir hout hin
    by_cases hi0 : i = 0
    · subst hi0
      intro u
      apply hClos
      have h1 := ncard_diffOne_join_ge Clos x u
      have h2 : r ≤ (Finset.univ.filter (fun b : Fin k => joinVec (flipBit x b) u ∈ Clos)).card := by
        have hout' : r ≤ (Finset.univ.filter (fun b : Fin k => ∀ u' : Fin m → Bool, joinVec (flipBit x b) u' ∈ Clos)).card := by
          simpa using hout
        refine hout'.trans (Finset.card_le_card ?_)
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact hb u
      omega
    · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
      let C_x : Set (Fin m → Bool) := {u : Fin m → Bool | joinVec x u ∈ Clos}
      have hSC : S i ⊆ C_x := fun u hu => hin hi1 u hu
      have hCxClosed : ClosedH m i C_x := by
        intro u hu
        apply hClos
        have h1 := ncard_diffOne_join_ge Clos x u
        have h2 : r - i ≤ (Finset.univ.filter (fun b : Fin k => joinVec (flipBit x b) u ∈ Clos)).card := by
          refine hout.trans (Finset.card_le_card ?_)
          intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          exact hb u
        rw [ncard_diffOne_eq] at hu
        have h3 : i ≤ (Finset.univ.filter (fun j : Fin m => joinVec x (flipBit u j) ∈ Clos)).card := hu
        omega
      intro u
      obtain ⟨n, hn⟩ := hPerc i hi1 hir u
      exact percIter_subset_of_closed hSC hCxClosed n hn
  -- Strong induction on t : ℕ
  have hind : ∀ t : ℕ,
      (∀ x : Fin k → Bool, T x r ≤ t → ∀ u : Fin m → Bool, joinVec x u ∈ Clos) ∧
      (∀ x : Fin k → Bool, ∀ j : ℕ, 1 ≤ j → j < r → T x j ≤ t →
        ∀ u : Fin m → Bool, u ∈ S j → joinVec x u ∈ Clos) := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      have hpart2 : ∀ x : Fin k → Bool, T x r ≤ t → ∀ u : Fin m → Bool, joinVec x u ∈ Clos := by
        intro x hxt
        rcases lt_or_eq_of_le hxt with hlt | heq
        · exact (ih (T x r) hlt).1 x le_rfl
        · obtain ⟨_, _, htr⟩ := hW x
          rcases htr with ⟨her, _⟩ | ⟨i, hir, hi_cond, hout⟩
          · -- ell x = r, so S_r^x ⊆ A ⊆ Clos, and r - r = 0 outer neighbors needed
            apply hfiber x r le_rfl (by simp)
            intro hr1 u hu
            apply hAC
            simp only [A, Set.mem_ofPred_eq, splitL_joinVec, splitR_joinVec, her]
            exact ⟨hr1, hu⟩
          · apply hfiber x i (le_of_lt hir)
            · refine hout.trans (Finset.card_le_card ?_)
              intro b hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
              exact (ih (T (flipBit x b) r) (by omega)).1 (flipBit x b) le_rfl
            · intro hi1 u hu
              rcases hi_cond with rfl | hlt
              · omega
              · exact (ih (T x i) (by omega)).2 x i hi1 hir le_rfl u hu
      refine ⟨hpart2, ?_⟩
      intro x j hj1 hjr hjt u hu
      rcases lt_or_eq_of_le hjt with hlt | heq
      · exact (ih (T x j) hlt).2 x j hj1 hjr le_rfl u hu
      · obtain ⟨hell_le, htj, _⟩ := hW x
        rcases htj j hj1 hjr with ⟨hjell, _⟩ | htr_le | hnbrs
        · by_cases her : ell x = r
          · apply hfiber x r le_rfl (by simp)
            intro hr1 u' hu'
            apply hAC
            simp only [A, Set.mem_ofPred_eq, splitL_joinVec, splitR_joinVec, her]
            exact ⟨hr1, hu'⟩
          · have hlt_r : ell x < r := Nat.lt_of_le_of_ne hell_le her
            apply hAC
            simp only [A, Set.mem_ofPred_eq, splitL_joinVec, splitR_joinVec]
            exact ⟨hj1.trans hjell, hMono j (ell x) hj1 hjell hlt_r hu⟩
        · exact hpart2 x (htr_le.trans hjt) u
        · apply hClos
          have h1 := ncard_diffOne_join_ge Clos x u
          have h2 : r ≤ (Finset.univ.filter (fun b : Fin k => joinVec (flipBit x b) u ∈ Clos)).card := by
            refine hnbrs.trans (Finset.card_le_card ?_)
            intro b hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
            exact (ih (T (flipBit x b) j) (by omega)).2 (flipBit x b) j hj1 hjr le_rfl u hu
          omega
  intro v
  have hv : v ∈ Clos := by
    rw [← joinVec_split v]
    exact (hind (T (splitL v) r)).1 (splitL v) le_rfl (splitR v)
  exact Set.mem_iUnion.mp hv

theorem lift_ncard {k m r : ℕ}
    (ell : (Fin k → Bool) → ℕ)
    (hell : ∀ x, ell x ≤ r)
    (S : ℕ → Set (Fin m → Bool)) :
    ({v : Fin (k + m) → Bool | 1 ≤ ell (splitL v) ∧ splitR v ∈ S (ell (splitL v))}).ncard =
      ∑ i ∈ Finset.Icc 1 r, {x : Fin k → Bool | ell x = i}.ncard * (S i).ncard := by
  classical
  let A : Set (Fin (k + m) → Bool) :=
    {v : Fin (k + m) → Bool | 1 ≤ ell (splitL v) ∧ splitR v ∈ S (ell (splitL v))}
  let P : Set ((Fin k → Bool) × (Fin m → Bool)) :=
    {p | 1 ≤ ell p.1 ∧ p.2 ∈ S (ell p.1)}
  have himg : A = (joinEquiv k m) '' P := by
    ext v
    simp only [A, P, Set.mem_ofPred_eq, Set.mem_image, joinEquiv, Equiv.coe_fn_mk]
    constructor
    · intro hv
      refine ⟨(splitL v, splitR v), hv, joinVec_split v⟩
    · rintro ⟨⟨x, u⟩, hp, rfl⟩
      simpa [splitL_joinVec, splitR_joinVec] using hp
  change A.ncard = _
  rw [himg, Set.ncard_image_of_injective _ (joinEquiv k m).injective]
  have hPfin : P = ((Finset.univ.filter (fun p : (Fin k → Bool) × (Fin m → Bool) =>
      1 ≤ ell p.1 ∧ p.2 ∈ S (ell p.1)) : Finset _) : Set _) := by
    ext p; simp [P]
  rw [hPfin, Set.ncard_coe_finset]
  let f : (Fin k → Bool) → Finset ((Fin k → Bool) × (Fin m → Bool)) :=
    fun x => if 1 ≤ ell x then Finset.image (fun u => (x, u)) (Finset.univ.filter (· ∈ S (ell x))) else ∅
  have hbi : Finset.univ.filter (fun p : (Fin k → Bool) × (Fin m → Bool) =>
      1 ≤ ell p.1 ∧ p.2 ∈ S (ell p.1)) = Finset.univ.biUnion f := by
    ext ⟨x, u⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, f]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨x, ?_⟩
      simp [h1, h2]
    · rintro ⟨x', hx'⟩
      split_ifs at hx' with h1
      · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
        rcases hx' with ⟨u', hu', hpair⟩
        cases hpair
        exact ⟨h1, hu'⟩
      · simp at hx'
  rw [hbi, Finset.card_biUnion]
  · have hstep : ∀ x : Fin k → Bool,
        (f x).card = if 1 ≤ ell x then (S (ell x)).ncard else 0 := by
      intro x
      dsimp only [f]
      split_ifs with h1
      · rw [Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)]
        rw [← Set.ncard_coe_finset]
        congr 1; ext u; simp
      · simp
    simp_rw [hstep]
    have hpart : (∑ x : Fin k → Bool, if 1 ≤ ell x then (S (ell x)).ncard else 0) =
        ∑ i ∈ Finset.Icc 1 r, ∑ x ∈ Finset.univ.filter (fun x : Fin k → Bool => ell x = i),
          (S i).ncard := by
      let g : (Fin k → Bool) → ℕ := fun x => if 1 ≤ ell x then (S (ell x)).ncard else 0
      have hcongr : ∑ i ∈ Finset.Icc 1 r,
          ∑ x ∈ Finset.univ.filter (fun x : Fin k → Bool => ell x = i), (S i).ncard =
          ∑ i ∈ Finset.Icc 1 r,
          ∑ x ∈ Finset.univ.filter (fun x : Fin k → Bool => ell x = i), g x := by
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun x hx => ?_
        simp only [Finset.mem_Icc] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp [g, hx, hi.1]
      rw [hcongr, ← Finset.sum_biUnion]
      · symm
        refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
        · intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_Icc, Finset.mem_filter, not_exists, not_and] at hx
          have h0 : ¬ 1 ≤ ell x := fun h1 => hx (ell x) ⟨h1, hell x⟩ rfl
          simp [h0]
        · intro x _; rfl
      · intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hxi hxj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
        exact hij (hxi.symm.trans hxj)
    rw [hpart]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset]
    congr 1
    congr 1
    ext x; simp
  · intro x _ y _ hxy
    change Disjoint (f x) (f y)
    rw [Finset.disjoint_left]
    intro p hpx hpy
    dsimp only [f] at hpx hpy
    split_ifs at hpx with h1
    · split_ifs at hpy with h2
      · simp only [Finset.mem_image] at hpx hpy
        rcases hpx with ⟨_, _, rfl⟩
        rcases hpy with ⟨_, _, hpair⟩
        cases hpair
        exact hxy rfl
      · simp at hpy
    · simp at hpx

/-! ### Section 3: Non-indexed Binary Tree Zipper for Fast Kernel Verification -/

inductive BTree
  | L : ℕ → BTree
  | N : BTree → BTree → BTree

def BTree.l : BTree → BTree | .N l _ => l | t => t
def BTree.r : BTree → BTree | .N _ r => r | t => t
def BTree.v : BTree → ℕ | .L a => a | _ => 0

def BTree.wf : ℕ → BTree → Bool
  | 0, .L _ => true
  | d + 1, .N l r => l.wf d && r.wf d
  | _, _ => false

def BTree.get : ∀ {d : ℕ}, BTree → (Fin d → Bool) → ℕ
  | 0, .L a, _ => a
  | _ + 1, .N l r, v => if v 0 then r.get (v ∘ Fin.succ) else l.get (v ∘ Fin.succ)
  | _, _, _ => 0

def mapL : List BTree → List BTree
  | [] => []
  | t :: ts => t.l :: mapL ts

def mapR : List BTree → List BTree
  | [] => []
  | t :: ts => t.r :: mapR ts

def checkCube (P : ℕ → List BTree → Bool) : BTree → List BTree → Bool
  | .L a, nbrs => P a nbrs
  | .N l r, nbrs =>
    checkCube P l (r :: mapL nbrs) && checkCube P r (l :: mapR nbrs)

lemma checkCube_N (P : ℕ → List BTree → Bool) (l r : BTree) (ns : List BTree)
    (hl : checkCube P l (r :: mapL ns) = true)
    (hr : checkCube P r (l :: mapR ns) = true) :
    checkCube P (.N l r) ns = true := by
  simp only [checkCube, hl, hr, Bool.and_self]

lemma wf_N_inv {d : ℕ} {l r : BTree} (h : (BTree.N l r).wf (d + 1) = true) :
    l.wf d = true ∧ r.wf d = true := by
  simp only [BTree.wf, Bool.and_eq_true] at h
  exact h

lemma mapL_wf {d : ℕ} {ns : List BTree} (h : ∀ s ∈ ns, s.wf (d + 1) = true) :
    ∀ s ∈ mapL ns, s.wf d = true := by
  induction ns with
  | nil => simp [mapL]
  | cons a as ih =>
    intro s hs
    simp only [mapL, List.mem_cons] at hs
    rcases hs with rfl | hs
    · have ha := h a (List.mem_cons_self ..)
      cases a with
      | L _ => simp [BTree.wf] at ha
      | N l r => exact (wf_N_inv ha).1
    · exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) s hs

lemma mapR_wf {d : ℕ} {ns : List BTree} (h : ∀ s ∈ ns, s.wf (d + 1) = true) :
    ∀ s ∈ mapR ns, s.wf d = true := by
  induction ns with
  | nil => simp [mapR]
  | cons a as ih =>
    intro s hs
    simp only [mapR, List.mem_cons] at hs
    rcases hs with rfl | hs
    · have ha := h a (List.mem_cons_self ..)
      cases a with
      | L _ => simp [BTree.wf] at ha
      | N l r => exact (wf_N_inv ha).2
    · exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) s hs

lemma mapL_eval {d : ℕ} (ns : List BTree) (v : Fin (d + 1) → Bool)
    (hv0 : v 0 = false) (hwf : ∀ s ∈ ns, s.wf (d + 1) = true) :
    (mapL ns).map (fun s => BTree.L (s.get (v ∘ Fin.succ))) =
      ns.map (fun s => BTree.L (s.get v)) := by
  induction ns with
  | nil => rfl
  | cons a as ih =>
    simp only [mapL, List.map_cons]
    congr 1
    · have ha := hwf a (List.mem_cons_self ..)
      cases a with
      | L _ => simp [BTree.wf] at ha
      | N l r => simp [BTree.l, BTree.get, hv0]
    · exact ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx))

lemma mapR_eval {d : ℕ} (ns : List BTree) (v : Fin (d + 1) → Bool)
    (hv0 : v 0 = true) (hwf : ∀ s ∈ ns, s.wf (d + 1) = true) :
    (mapR ns).map (fun s => BTree.L (s.get (v ∘ Fin.succ))) =
      ns.map (fun s => BTree.L (s.get v)) := by
  induction ns with
  | nil => rfl
  | cons a as ih =>
    simp only [mapR, List.map_cons]
    congr 1
    · have ha := hwf a (List.mem_cons_self ..)
      cases a with
      | L _ => simp [BTree.wf] at ha
      | N l r => simp [BTree.r, BTree.get, hv0]
    · exact ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx))

lemma flipBit_zero_succ {d : ℕ} (v : Fin (d + 1) → Bool) :
    (flipBit v 0) ∘ Fin.succ = v ∘ Fin.succ := by
  funext j
  simp [flipBit, Fin.succ_ne_zero]

lemma flipBit_succ_zero {d : ℕ} (v : Fin (d + 1) → Bool) (j : Fin d) :
    flipBit v (Fin.succ j) 0 = v 0 := by
  simp [flipBit, (Fin.succ_ne_zero j).symm]

lemma flipBit_succ_comp {d : ℕ} (v : Fin (d + 1) → Bool) (j : Fin d) :
    (flipBit v (Fin.succ j)) ∘ Fin.succ = flipBit (v ∘ Fin.succ) j := by
  funext i
  simp only [Function.comp_apply, flipBit]
  have hiff : Fin.succ i = Fin.succ j ↔ i = j := Fin.succ_inj
  split_ifs <;> simp_all

theorem checkCube_sound (P : ℕ → List BTree → Bool) :
    ∀ {d : ℕ} (t : BTree) (ns : List BTree),
      t.wf d = true →
      (∀ s ∈ ns, s.wf d = true) →
      checkCube P t ns = true →
      ∀ v : Fin d → Bool,
        ∃ L : List BTree,
          P (t.get v) L = true ∧
          L.Perm (List.ofFn (fun i : Fin d => BTree.L (t.get (flipBit v i))) ++
                  ns.map (fun s => BTree.L (s.get v))) := by
  intro d
  induction d with
  | zero =>
    intro t ns ht hns hchk v
    cases t with
    | N _ _ => simp [BTree.wf] at ht
    | L a =>
      refine ⟨ns, ?_, ?_⟩
      · simpa [checkCube, BTree.get] using hchk
      · have hns_eq : ns = ns.map (fun s => BTree.L (s.get v)) := by
          clear hchk
          induction ns with
          | nil => rfl
          | cons s ss ih =>
            have hs := hns s (List.mem_cons_self ..)
            cases s with
            | N _ _ => simp [BTree.wf] at hs
            | L b =>
              simp only [List.map_cons, BTree.get]
              congr 1
              exact ih (fun x hx => hns x (List.mem_cons_of_mem _ hx))
        rw [List.ofFn_zero, List.nil_append, ← hns_eq]
  | succ d ih =>
    intro t ns ht hns hchk v
    cases t with
    | L _ => simp [BTree.wf] at ht
    | N l r =>
      obtain ⟨hlwf, hrwf⟩ := wf_N_inv ht
      simp only [checkCube, Bool.and_eq_true] at hchk
      obtain ⟨hchkl, hchkr⟩ := hchk
      cases hv0 : v 0 with
      | false =>
        have hns' : ∀ s ∈ r :: mapL ns, s.wf d = true := by
          intro s hs
          rcases List.mem_cons.mp hs with rfl | hs
          · exact hrwf
          · exact mapL_wf hns s hs
        obtain ⟨L, hPL, hPerm⟩ := ih l (r :: mapL ns) hlwf hns' hchkl (v ∘ Fin.succ)
        refine ⟨L, ?_, ?_⟩
        · simpa [BTree.get, hv0] using hPL
        · refine hPerm.trans ?_
          rw [List.ofFn_succ]
          have h0 : BTree.L ((BTree.N l r).get (flipBit v 0)) = BTree.L (r.get (v ∘ Fin.succ)) := by
            have hf0 : flipBit v 0 0 = true := by simp [flipBit, hv0]
            simp [BTree.get, hf0, flipBit_zero_succ]
          have hsucc : (fun i : Fin d => BTree.L ((BTree.N l r).get (flipBit v (Fin.succ i)))) =
              (fun i : Fin d => BTree.L (l.get (flipBit (v ∘ Fin.succ) i))) := by
            funext i
            simp [BTree.get, flipBit_succ_zero, hv0, flipBit_succ_comp]
          rw [h0, hsucc, List.map_cons, mapL_eval ns v hv0 hns]
          exact List.perm_middle
      | true =>
        have hns' : ∀ s ∈ l :: mapR ns, s.wf d = true := by
          intro s hs
          rcases List.mem_cons.mp hs with rfl | hs
          · exact hlwf
          · exact mapR_wf hns s hs
        obtain ⟨L, hPL, hPerm⟩ := ih r (l :: mapR ns) hrwf hns' hchkr (v ∘ Fin.succ)
        refine ⟨L, ?_, ?_⟩
        · simpa [BTree.get, hv0] using hPL
        · refine hPerm.trans ?_
          rw [List.ofFn_succ]
          have h0 : BTree.L ((BTree.N l r).get (flipBit v 0)) = BTree.L (l.get (v ∘ Fin.succ)) := by
            have hf0 : flipBit v 0 0 = false := by simp [flipBit, hv0]
            simp [BTree.get, hf0, flipBit_zero_succ]
          have hsucc : (fun i : Fin d => BTree.L ((BTree.N l r).get (flipBit v (Fin.succ i)))) =
              (fun i : Fin d => BTree.L (r.get (flipBit (v ∘ Fin.succ) i))) := by
            funext i
            simp [BTree.get, flipBit_succ_zero, hv0, flipBit_succ_comp]
          rw [h0, hsucc, List.map_cons, mapR_eval ns v hv0 hns]
          exact List.perm_middle

def getE (x : ℕ) : ℕ := x % 8
def getT1 (x : ℕ) : ℕ := (x / 8) % 64
def getT2 (x : ℕ) : ℕ := (x / 512) % 64
def getT3 (x : ℕ) : ℕ := (x / 32768) % 64
def getT4 (x : ℕ) : ℕ := x / 2097152

def hasLT (proj : ℕ → ℕ) (b : ℕ) : ℕ → List BTree → Bool
  | 0, _ => true
  | _, [] => false
  | k + 1, t :: xs =>
    if Nat.blt (proj t.v) b then hasLT proj b k xs else hasLT proj b (k + 1) xs

lemma hasLT_sound (proj : ℕ → ℕ) (b : ℕ) :
    ∀ (k : ℕ) (L : List BTree),
      hasLT proj b k L = true →
      k ≤ (L.filter (fun s => decide (proj s.v < b))).length := by
  intro k L
  induction L generalizing k with
  | nil =>
    cases k with
    | zero => intro _; simp
    | succ k => simp [hasLT]
  | cons t ts ih =>
    cases k with
    | zero => intro _; exact Nat.zero_le _
    | succ k =>
      intro h
      simp only [hasLT] at h
      simp only [List.filter_cons]
      by_cases hlt : proj t.v < b
      · have hblt : Nat.blt (proj t.v) b = true := by
          simpa [Nat.blt_eq] using hlt
        rw [if_pos hblt] at h
        have hdec : decide (proj t.v < b) = true := decide_eq_true hlt
        rw [hdec]
        exact Nat.succ_le_succ (ih k h)
      · have hblt : Nat.blt (proj t.v) b = false := by
          cases hb : Nat.blt (proj t.v) b
          · rfl
          · exact (hlt ((Nat.blt_eq ..).mp hb)).elim
        rw [if_neg (by rw [hblt]; decide)] at h
        have hdec : decide (proj t.v < b) = false := decide_eq_false hlt
        rw [hdec]
        exact ih (k + 1) h

lemma card_filter_of_perm {d : ℕ} (t : BTree) (v : Fin d → Bool)
    (proj : ℕ → ℕ) (b : ℕ) (L : List BTree)
    (hPerm : L.Perm (List.ofFn (fun i : Fin d => BTree.L (t.get (flipBit v i))))) :
    (L.filter (fun s => decide (proj s.v < b))).length =
      (Finset.univ.filter (fun i : Fin d => proj (t.get (flipBit v i)) < b)).card := by
  rw [(hPerm.filter _).length_eq]
  rw [← List.countP_eq_length_filter]
  have h1 : (List.ofFn (fun i : Fin d => BTree.L (t.get (flipBit v i)))).countP
      (fun s => decide (proj s.v < b)) =
      (List.finRange d).countP (fun i : Fin d => decide (proj (t.get (flipBit v i)) < b)) := by
    rw [List.ofFn_eq_map, List.countP_map]
    rfl
  rw [h1, List.countP_eq_length_filter]
  have hnodup : ((List.finRange d).filter (fun i : Fin d => decide (proj (t.get (flipBit v i)) < b))).Nodup :=
    (List.nodup_finRange d).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext i
  simp

def countE (c : ℕ) : BTree → ℕ
  | .L a => if Nat.beq (getE a) c then 1 else 0
  | .N l r => countE c l + countE c r

lemma countE_eq (c : ℕ) :
    ∀ {d : ℕ} (t : BTree), t.wf d = true →
      {v : Fin d → Bool | getE (t.get v) = c}.ncard = countE c t := by
  intro d
  induction d with
  | zero =>
    intro t ht
    cases t with
    | N _ _ => simp [BTree.wf] at ht
    | L a =>
      simp only [countE, BTree.get]
      by_cases h : getE a = c
      · have hbeq : Nat.beq (getE a) c = true := by simpa using h
        rw [if_pos hbeq]
        have huniv : {v : Fin 0 → Bool | getE a = c} = Set.univ := by ext v; simp [h]
        rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card]
        simp
      · have hbeq : Nat.beq (getE a) c = false := by
          cases hb : Nat.beq (getE a) c
          · rfl
          · exact (h (Nat.eq_of_beq_eq_true hb)).elim
        rw [if_neg (by rw [hbeq]; decide)]
        have hemp : {v : Fin 0 → Bool | getE a = c} = ∅ := by ext v; simp [h]
        rw [hemp, Set.ncard_empty]
  | succ d ih =>
    intro t ht
    cases t with
    | L _ => simp [BTree.wf] at ht
    | N l r =>
      obtain ⟨hlwf, hrwf⟩ := wf_N_inv ht
      simp only [countE]
      rw [← ih l hlwf, ← ih r hrwf]
      let S := {v : Fin (d + 1) → Bool | getE ((BTree.N l r).get v) = c}
      let S0 := {v : Fin (d + 1) → Bool | v 0 = false ∧ getE ((BTree.N l r).get v) = c}
      let S1 := {v : Fin (d + 1) → Bool | v 0 = true ∧ getE ((BTree.N l r).get v) = c}
      have hunion : S = S0 ∪ S1 := by
        ext v
        simp only [S, S0, S1, Set.mem_union, Set.mem_ofPred_eq]
        cases v 0 <;> simp
      have hdisj : Disjoint S0 S1 := by
        rw [Set.disjoint_left]
        intro v hv0 hv1
        simp only [S0, S1, Set.mem_ofPred_eq] at hv0 hv1
        rw [hv0.1] at hv1
        exact Bool.false_ne_true hv1.1
      have h0 : S0.ncard = {v : Fin d → Bool | getE (l.get v) = c}.ncard := by
        let g0 : (Fin d → Bool) → (Fin (d + 1) → Bool) := fun u => Fin.cons false u
        have hg0 : Function.Injective g0 := fun a b h => by
          funext i; have := congrFun h (Fin.succ i); simpa [g0] using this
        have himg : S0 = g0 '' {v : Fin d → Bool | getE (l.get v) = c} := by
          ext v
          simp only [S0, Set.mem_ofPred_eq, Set.mem_image]
          constructor
          · rintro ⟨hv0, hv⟩
            refine ⟨v ∘ Fin.succ, ?_, ?_⟩
            · simpa [BTree.get, hv0] using hv
            · funext i; refine Fin.cases ?_ ?_ i
              · simpa [g0] using hv0.symm
              · intro j; simp [g0]
          · rintro ⟨u, hu, rfl⟩
            refine ⟨by simp [g0], ?_⟩
            have hcomp : g0 u ∘ Fin.succ = u := by funext j; simp [g0]
            have hzero : g0 u 0 = false := by simp [g0]
            simpa [BTree.get, hzero, hcomp] using hu
        rw [himg, Set.ncard_image_of_injective _ hg0]
      have h1 : S1.ncard = {v : Fin d → Bool | getE (r.get v) = c}.ncard := by
        let g1 : (Fin d → Bool) → (Fin (d + 1) → Bool) := fun u => Fin.cons true u
        have hg1 : Function.Injective g1 := fun a b h => by
          funext i; have := congrFun h (Fin.succ i); simpa [g1] using this
        have himg : S1 = g1 '' {v : Fin d → Bool | getE (r.get v) = c} := by
          ext v
          simp only [S1, Set.mem_ofPred_eq, Set.mem_image]
          constructor
          · rintro ⟨hv0, hv⟩
            refine ⟨v ∘ Fin.succ, ?_, ?_⟩
            · simpa [BTree.get, hv0] using hv
            · funext i; refine Fin.cases ?_ ?_ i
              · simpa [g1] using hv0.symm
              · intro j; simp [g1]
          · rintro ⟨u, hu, rfl⟩
            refine ⟨by simp [g1], ?_⟩
            have hcomp : g1 u ∘ Fin.succ = u := by funext j; simp [g1]
            have hzero : g1 u 0 = true := by simp [g1]
            simpa [BTree.get, hzero, hcomp] using hu
        rw [himg, Set.ncard_image_of_injective _ hg1]
      change S.ncard = _
      rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite S0) (Set.toFinite S1), h0, h1]

/-! ### Section 3b: Predicates okPerc, ok3, ok4 and Soundness -/

def okPerc (r : ℕ) (a : ℕ) (nbrs : List BTree) : Bool :=
  if Nat.beq (getE a) 1 then Nat.beq (getT1 a) 0
  else hasLT getT1 (getT1 a) r nbrs

lemma percolates_of_BTree {d r : ℕ} (hr : 1 ≤ r) (t : BTree)
    (hwf : t.wf d = true) (hchk : checkCube (okPerc r) t [] = true) :
    PercolatesH d r {v : Fin d → Bool | getE (t.get v) = 1} := by
  apply percolates_of_time hr (fun v => getT1 (t.get v))
  intro v
  obtain ⟨L, hPL, hPerm⟩ := checkCube_sound (okPerc r) t [] hwf (by simp) hchk v
  rw [List.map_nil, List.append_nil] at hPerm
  simp only [okPerc] at hPL
  by_cases he : getE (t.get v) = 1
  · left
    have hbeq : Nat.beq (getE (t.get v)) 1 = true := by simpa using he
    rw [if_pos hbeq] at hPL
    exact ⟨he, Nat.eq_of_beq_eq_true hPL⟩
  · right
    have hbeq : Nat.beq (getE (t.get v)) 1 = false := by
      cases hb : Nat.beq (getE (t.get v)) 1
      · rfl
      · exact (he (Nat.eq_of_beq_eq_true hb)).elim
    rw [if_neg (by rw [hbeq]; decide)] at hPL
    have hlen := hasLT_sound getT1 (getT1 (t.get v)) r L hPL
    rwa [card_filter_of_perm t v getT1 (getT1 (t.get v)) L hPerm] at hlen

def ok3 (a : ℕ) (nbrs : List BTree) : Bool :=
  let e := getE a
  let t1 := getT1 a
  let t2 := getT2 a
  let t3 := getT3 a
  Nat.ble e 3 &&
  (if Nat.ble 1 e then Nat.beq t1 0 else if Nat.ble t3 t1 then true else hasLT getT1 t1 3 nbrs) &&
  (if Nat.ble 2 e then Nat.beq t2 0 else if Nat.ble t3 t2 then true else hasLT getT2 t2 3 nbrs) &&
  (if Nat.beq e 3 then Nat.beq t3 0
   else if Nat.blt t2 t3 then hasLT getT3 t3 1 nbrs
   else if Nat.blt t1 t3 then hasLT getT3 t3 2 nbrs
   else hasLT getT3 t3 3 nbrs)

def T3Of (t : BTree) {d : ℕ} (v : Fin d → Bool) : ℕ → ℕ
  | 1 => getT1 (t.get v)
  | 2 => getT2 (t.get v)
  | 3 => getT3 (t.get v)
  | _ => 0

lemma liftWitness3_of_BTree {d : ℕ} (t : BTree)
    (hwf : t.wf d = true) (hchk : checkCube ok3 t [] = true) :
    LiftWitness d 3 (fun v => getE (t.get v)) (T3Of t) := by
  intro x
  obtain ⟨L, hPL, hPerm⟩ := checkCube_sound ok3 t [] hwf (by simp) hchk x
  rw [List.map_nil, List.append_nil] at hPerm
  simp only [ok3, Bool.and_eq_true] at hPL
  obtain ⟨⟨⟨he3, hp1⟩, hp2⟩, hp3⟩ := hPL
  refine ⟨Nat.le_of_ble_eq_true he3, ?_, ?_⟩
  · intro j hj1 hj3
    have hj : j = 1 ∨ j = 2 := by omega
    rcases hj with rfl | rfl
    · dsimp only [T3Of]
      by_cases h1 : 1 ≤ getE (t.get x)
      · rw [if_pos (Nat.ble_eq_true_of_le h1)] at hp1
        exact Or.inl ⟨h1, Nat.eq_of_beq_eq_true hp1⟩
      · rw [if_neg (by intro hb; exact h1 (Nat.le_of_ble_eq_true hb))] at hp1
        by_cases hle : getT3 (t.get x) ≤ getT1 (t.get x)
        · exact Or.inr (Or.inl hle)
        · rw [if_neg (by intro hb; exact hle (Nat.le_of_ble_eq_true hb))] at hp1
          have hlen := hasLT_sound getT1 (getT1 (t.get x)) 3 L hp1
          rw [card_filter_of_perm t x getT1 (getT1 (t.get x)) L hPerm] at hlen
          exact Or.inr (Or.inr hlen)
    · dsimp only [T3Of]
      by_cases h2 : 2 ≤ getE (t.get x)
      · rw [if_pos (Nat.ble_eq_true_of_le h2)] at hp2
        exact Or.inl ⟨h2, Nat.eq_of_beq_eq_true hp2⟩
      · rw [if_neg (by intro hb; exact h2 (Nat.le_of_ble_eq_true hb))] at hp2
        by_cases hle : getT3 (t.get x) ≤ getT2 (t.get x)
        · exact Or.inr (Or.inl hle)
        · rw [if_neg (by intro hb; exact hle (Nat.le_of_ble_eq_true hb))] at hp2
          have hlen := hasLT_sound getT2 (getT2 (t.get x)) 3 L hp2
          rw [card_filter_of_perm t x getT2 (getT2 (t.get x)) L hPerm] at hlen
          exact Or.inr (Or.inr hlen)
  · dsimp only [T3Of]
    by_cases h3 : getE (t.get x) = 3
    · rw [if_pos (by simpa using h3)] at hp3
      exact Or.inl ⟨h3, Nat.eq_of_beq_eq_true hp3⟩
    · rw [if_neg (by intro hb; exact h3 (Nat.eq_of_beq_eq_true hb))] at hp3
      right
      by_cases h23 : getT2 (t.get x) < getT3 (t.get x)
      · rw [if_pos ((Nat.blt_eq ..).mpr h23)] at hp3
        have hlen := hasLT_sound getT3 (getT3 (t.get x)) 1 L hp3
        rw [card_filter_of_perm t x getT3 (getT3 (t.get x)) L hPerm] at hlen
        exact ⟨2, by omega, Or.inr h23, hlen⟩
      · rw [if_neg (by intro hb; exact h23 ((Nat.blt_eq ..).mp hb))] at hp3
        by_cases h13 : getT1 (t.get x) < getT3 (t.get x)
        · rw [if_pos ((Nat.blt_eq ..).mpr h13)] at hp3
          have hlen := hasLT_sound getT3 (getT3 (t.get x)) 2 L hp3
          rw [card_filter_of_perm t x getT3 (getT3 (t.get x)) L hPerm] at hlen
          exact ⟨1, by omega, Or.inr h13, hlen⟩
        · rw [if_neg (by intro hb; exact h13 ((Nat.blt_eq ..).mp hb))] at hp3
          have hlen := hasLT_sound getT3 (getT3 (t.get x)) 3 L hp3
          rw [card_filter_of_perm t x getT3 (getT3 (t.get x)) L hPerm] at hlen
          exact ⟨0, by omega, Or.inl rfl, hlen⟩

def ok4 (a : ℕ) (nbrs : List BTree) : Bool :=
  let e := getE a
  let t1 := getT1 a
  let t2 := getT2 a
  let t3 := getT3 a
  let t4 := getT4 a
  Nat.ble e 4 &&
  (if Nat.ble 1 e then Nat.beq t1 0 else if Nat.ble t4 t1 then true else hasLT getT1 t1 4 nbrs) &&
  (if Nat.ble 2 e then Nat.beq t2 0 else if Nat.ble t4 t2 then true else hasLT getT2 t2 4 nbrs) &&
  (if Nat.ble 3 e then Nat.beq t3 0 else if Nat.ble t4 t3 then true else hasLT getT3 t3 4 nbrs) &&
  (if Nat.beq e 4 then Nat.beq t4 0
   else if Nat.blt t3 t4 then hasLT getT4 t4 1 nbrs
   else if Nat.blt t2 t4 then hasLT getT4 t4 2 nbrs
   else if Nat.blt t1 t4 then hasLT getT4 t4 3 nbrs
   else hasLT getT4 t4 4 nbrs)

def T4Of (t : BTree) {d : ℕ} (v : Fin d → Bool) : ℕ → ℕ
  | 1 => getT1 (t.get v)
  | 2 => getT2 (t.get v)
  | 3 => getT3 (t.get v)
  | 4 => getT4 (t.get v)
  | _ => 0

lemma liftWitness4_of_BTree {d : ℕ} (t : BTree)
    (hwf : t.wf d = true) (hchk : checkCube ok4 t [] = true) :
    LiftWitness d 4 (fun v => getE (t.get v)) (T4Of t) := by
  intro x
  obtain ⟨L, hPL, hPerm⟩ := checkCube_sound ok4 t [] hwf (by simp) hchk x
  rw [List.map_nil, List.append_nil] at hPerm
  simp only [ok4, Bool.and_eq_true] at hPL
  obtain ⟨⟨⟨⟨he4, hp1⟩, hp2⟩, hp3⟩, hp4⟩ := hPL
  refine ⟨Nat.le_of_ble_eq_true he4, ?_, ?_⟩
  · intro j hj1 hj4
    have hj : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj with rfl | rfl | rfl
    · dsimp only [T4Of]
      by_cases h1 : 1 ≤ getE (t.get x)
      · rw [if_pos (Nat.ble_eq_true_of_le h1)] at hp1
        exact Or.inl ⟨h1, Nat.eq_of_beq_eq_true hp1⟩
      · rw [if_neg (by intro hb; exact h1 (Nat.le_of_ble_eq_true hb))] at hp1
        by_cases hle : getT4 (t.get x) ≤ getT1 (t.get x)
        · exact Or.inr (Or.inl hle)
        · rw [if_neg (by intro hb; exact hle (Nat.le_of_ble_eq_true hb))] at hp1
          have hlen := hasLT_sound getT1 (getT1 (t.get x)) 4 L hp1
          rw [card_filter_of_perm t x getT1 (getT1 (t.get x)) L hPerm] at hlen
          exact Or.inr (Or.inr hlen)
    · dsimp only [T4Of]
      by_cases h2 : 2 ≤ getE (t.get x)
      · rw [if_pos (Nat.ble_eq_true_of_le h2)] at hp2
        exact Or.inl ⟨h2, Nat.eq_of_beq_eq_true hp2⟩
      · rw [if_neg (by intro hb; exact h2 (Nat.le_of_ble_eq_true hb))] at hp2
        by_cases hle : getT4 (t.get x) ≤ getT2 (t.get x)
        · exact Or.inr (Or.inl hle)
        · rw [if_neg (by intro hb; exact hle (Nat.le_of_ble_eq_true hb))] at hp2
          have hlen := hasLT_sound getT2 (getT2 (t.get x)) 4 L hp2
          rw [card_filter_of_perm t x getT2 (getT2 (t.get x)) L hPerm] at hlen
          exact Or.inr (Or.inr hlen)
    · dsimp only [T4Of]
      by_cases h3 : 3 ≤ getE (t.get x)
      · rw [if_pos (Nat.ble_eq_true_of_le h3)] at hp3
        exact Or.inl ⟨h3, Nat.eq_of_beq_eq_true hp3⟩
      · rw [if_neg (by intro hb; exact h3 (Nat.le_of_ble_eq_true hb))] at hp3
        by_cases hle : getT4 (t.get x) ≤ getT3 (t.get x)
        · exact Or.inr (Or.inl hle)
        · rw [if_neg (by intro hb; exact hle (Nat.le_of_ble_eq_true hb))] at hp3
          have hlen := hasLT_sound getT3 (getT3 (t.get x)) 4 L hp3
          rw [card_filter_of_perm t x getT3 (getT3 (t.get x)) L hPerm] at hlen
          exact Or.inr (Or.inr hlen)
  · dsimp only [T4Of]
    by_cases h4 : getE (t.get x) = 4
    · rw [if_pos (by simpa using h4)] at hp4
      exact Or.inl ⟨h4, Nat.eq_of_beq_eq_true hp4⟩
    · rw [if_neg (by intro hb; exact h4 (Nat.eq_of_beq_eq_true hb))] at hp4
      right
      by_cases h34 : getT3 (t.get x) < getT4 (t.get x)
      · rw [if_pos ((Nat.blt_eq ..).mpr h34)] at hp4
        have hlen := hasLT_sound getT4 (getT4 (t.get x)) 1 L hp4
        rw [card_filter_of_perm t x getT4 (getT4 (t.get x)) L hPerm] at hlen
        exact ⟨3, by omega, Or.inr h34, hlen⟩
      · rw [if_neg (by intro hb; exact h34 ((Nat.blt_eq ..).mp hb))] at hp4
        by_cases h24 : getT2 (t.get x) < getT4 (t.get x)
        · rw [if_pos ((Nat.blt_eq ..).mpr h24)] at hp4
          have hlen := hasLT_sound getT4 (getT4 (t.get x)) 2 L hp4
          rw [card_filter_of_perm t x getT4 (getT4 (t.get x)) L hPerm] at hlen
          exact ⟨2, by omega, Or.inr h24, hlen⟩
        · rw [if_neg (by intro hb; exact h24 ((Nat.blt_eq ..).mp hb))] at hp4
          by_cases h14 : getT1 (t.get x) < getT4 (t.get x)
          · rw [if_pos ((Nat.blt_eq ..).mpr h14)] at hp4
            have hlen := hasLT_sound getT4 (getT4 (t.get x)) 3 L hp4
            rw [card_filter_of_perm t x getT4 (getT4 (t.get x)) L hPerm] at hlen
            exact ⟨1, by omega, Or.inr h14, hlen⟩
          · rw [if_neg (by intro hb; exact h14 ((Nat.blt_eq ..).mp hb))] at hp4
            have hlen := hasLT_sound getT4 (getT4 (t.get x)) 4 L hp4
            rw [card_filter_of_perm t x getT4 (getT4 (t.get x)) L hPerm] at hlen
            exact ⟨0, by omega, Or.inl rfl, hlen⟩

/-! ### Section 4a: S1 and S2 on Even-Dimensional Cubes -/

def zeroVec (d : ℕ) : Fin d → Bool := fun _ => false

def pairVec (p : ℕ) (i : Fin p) : Fin (2 * p) → Bool :=
  fun j => decide (j.val = 2 * i.val ∨ j.val = 2 * i.val + 1)

def S1 (d : ℕ) : Set (Fin d → Bool) := {zeroVec d}

def S2 (p : ℕ) : Set (Fin (2 * p) → Bool) :=
  {zeroVec (2 * p)} ∪ Set.range (pairVec p)

def weight {d : ℕ} (v : Fin d → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin d => v i = true)).card

lemma weight_zeroVec (d : ℕ) : weight (zeroVec d) = 0 := by
  simp [weight, zeroVec]

lemma weight_eq_zero_iff {d : ℕ} (v : Fin d → Bool) :
    weight v = 0 ↔ v = zeroVec d := by
  constructor
  · intro h
    funext i
    simp only [weight, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
      forall_true_left] at h
    cases hv : v i
    · rfl
    · exact (h (x := i) hv).elim
  · rintro rfl
    exact weight_zeroVec d

lemma weight_flipBit_of_true {d : ℕ} (v : Fin d → Bool) (i : Fin d) (hi : v i = true) :
    weight (flipBit v i) + 1 = weight v := by
  have h1 : Finset.univ.filter (fun j : Fin d => v j = true) =
      insert i (Finset.univ.filter (fun j : Fin d => flipBit v i j = true)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, flipBit]
    by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [hji]
  have hni : i ∉ Finset.univ.filter (fun j : Fin d => flipBit v i j = true) := by
    simp [flipBit, hi]
  rw [weight, weight, h1, Finset.card_insert_of_notMem hni]

lemma S1_ncard (d : ℕ) : (S1 d).ncard = 1 := by
  simp [S1]

lemma S1_percolates (d : ℕ) : PercolatesH d 1 (S1 d) := by
  apply percolates_of_time (le_refl 1) (fun v => weight v)
  intro v
  by_cases hv : weight v = 0
  · left
    exact ⟨(weight_eq_zero_iff v).mp hv, hv⟩
  · right
    have hpos : 0 < (Finset.univ.filter (fun i : Fin d => v i = true)).card := Nat.pos_of_ne_zero hv
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hmem : i ∈ Finset.univ.filter (fun j : Fin d => weight (flipBit v j) < weight v) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := weight_flipBit_of_true v i hi
      omega
    exact Finset.one_le_card.mpr ⟨i, hmem⟩

lemma S1_subset_S2 (p : ℕ) : S1 (2 * p) ⊆ S2 p := by
  intro v hv
  exact Or.inl hv

lemma pairVec_injective (p : ℕ) : Function.Injective (pairVec p) := by
  intro i j h
  have hi := congrFun h ⟨2 * i.val, by omega⟩
  simp only [pairVec, decide_eq_decide] at hi
  have h1 : 2 * i.val = 2 * j.val ∨ 2 * i.val = 2 * j.val + 1 := hi.mp (Or.inl trivial)
  apply Fin.ext
  omega

lemma zeroVec_not_mem_range_pairVec (p : ℕ) : zeroVec (2 * p) ∉ Set.range (pairVec p) := by
  rintro ⟨i, hi⟩
  have := congrFun hi ⟨2 * i.val, by omega⟩
  simp [pairVec, zeroVec] at this

lemma S2_ncard (p : ℕ) : (S2 p).ncard = p + 1 := by
  rw [S2, Set.ncard_union_eq]
  · rw [Set.ncard_singleton, Set.ncard_range_of_injective (pairVec_injective p),
      Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  · rw [Set.disjoint_singleton_left]
    exact zeroVec_not_mem_range_pairVec p

lemma S2_percolates (p : ℕ) : PercolatesH (2 * p) 2 (S2 p) := by
  classical
  -- Step 0: S2 p
  -- Step 1: all weight 1 vectors have 2 neighbors in S2 p (zeroVec and pairVec (i/2))
  -- Step >= 2: every vector of weight k >= 2 has k >= 2 neighbors of weight k - 1!
  have hweight : ∀ k : ℕ, ∀ v : Fin (2 * p) → Bool, weight v = k → v ∈ percIter (2 * p) 2 (S2 p) k := by
    intro k
    induction k with
    | zero =>
      intro v hv
      rw [(weight_eq_zero_iff v).mp hv]
      exact Or.inl rfl
    | succ k ih =>
      intro v hv
      cases k with
      | zero =>
        -- weight v = 1
        have hcard1 : (Finset.univ.filter (fun j : Fin (2 * p) => v j = true)).card = 1 := hv
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
        have hva : v a = true := by
          have : a ∈ Finset.univ.filter (fun j : Fin (2 * p) => v j = true) := by rw [ha]; simp
          simpa using this
        have hvother : ∀ j : Fin (2 * p), j ≠ a → v j = false := by
          intro j hja
          cases hj : v j
          · rfl
          · exfalso
            have : j ∈ Finset.univ.filter (fun i : Fin (2 * p) => v i = true) := by simp [hj]
            rw [ha, Finset.mem_singleton] at this
            exact hja this
        right
        change 2 ≤ {w | DiffOne v w ∧ w ∈ S2 p}.ncard
        rw [ncard_diffOne_eq]
        let b : Fin (2 * p) := ⟨if a.val % 2 = 0 then a.val + 1 else a.val - 1, by split_ifs <;> omega⟩
        have hab : a ≠ b := by
          intro h; have := congrArg Fin.val h; dsimp only [b] at this; split_ifs at this <;> omega
        have hfa : flipBit v a ∈ S2 p := by
          left
          funext j
          simp only [flipBit, zeroVec]
          split_ifs with hja
          · subst hja; simp [hva]
          · exact hvother j hja
        have hfb : flipBit v b ∈ S2 p := by
          right
          refine ⟨⟨a.val / 2, by omega⟩, ?_⟩
          funext j
          simp only [pairVec, flipBit]
          by_cases hjb : j = b
          · subst hjb
            have hvb : v b = false := hvother b hab.symm
            rw [if_pos rfl, hvb]
            have hcond : b.val = 2 * (a.val / 2) ∨ b.val = 2 * (a.val / 2) + 1 := by
              dsimp only [b]; split_ifs <;> omega
            simp [hcond]
          · rw [if_neg hjb]
            by_cases hja : j = a
            · rw [hja, hva]
              have hcond : a.val = 2 * (a.val / 2) ∨ a.val = 2 * (a.val / 2) + 1 := by omega
              simp [hcond]
            · rw [hvother j hja]
              have hne : ¬ (j.val = 2 * (a.val / 2) ∨ j.val = 2 * (a.val / 2) + 1) := by
                intro h
                have ha_ne : j.val ≠ a.val := fun e => hja (Fin.ext e)
                have hb_ne : j.val ≠ b.val := fun e => hjb (Fin.ext e)
                dsimp only [b] at hb_ne
                split_ifs at hb_ne <;> omega
              simp [hne]
        have hsub : ({a, b} : Finset (Fin (2 * p))) ⊆
            Finset.univ.filter (fun j : Fin (2 * p) => flipBit v j ∈ S2 p) := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hj with rfl | rfl <;> assumption
        have h2 : ({a, b} : Finset (Fin (2 * p))).card = 2 := Finset.card_pair hab
        have hle := Finset.card_le_card hsub
        omega
      | succ k =>
        -- weight v = k + 2 >= 2
        right
        change 2 ≤ {w | DiffOne v w ∧ w ∈ percIter (2 * p) 2 (S2 p) (k + 1)}.ncard
        rw [ncard_diffOne_eq]
        have hsub : Finset.univ.filter (fun j : Fin (2 * p) => v j = true) ⊆
            Finset.univ.filter (fun j : Fin (2 * p) => flipBit v j ∈ percIter (2 * p) 2 (S2 p) (k + 1)) := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          apply ih (flipBit v j)
          have := weight_flipBit_of_true v j hj
          omega
        have hle := Finset.card_le_card hsub
        change weight v ≤ _ at hle
        omega
  intro v
  exact ⟨weight v, hweight (weight v) v rfl⟩

/-! ### Section 4b: Verified Finite Certificates -/

def treeS3_6 : BTree := .N (.N (.N (.N (.N (.N (.L 1) (.L 24)) (.N (.L 8) (.L 1))) (.N (.N (.L 8) (.L 48)) (.N (.L 1) (.L 56)))) (.N (.N (.N (.L 8) (.L 32)) (.N (.L 32) (.L 40))) (.N (.N (.L 1) (.L 40)) (.N (.L 40) (.L 48))))) (.N (.N (.N (.N (.L 72) (.L 64)) (.N (.L 80) (.L 72))) (.N (.N (.L 80) (.L 56)) (.N (.L 88) (.L 80)))) (.N (.N (.N (.L 80) (.L 72)) (.N (.L 88) (.L 80))) (.N (.N (.L 88) (.L 1)) (.N (.L 96) (.L 88)))))) (.N (.N (.N (.N (.N (.L 8) (.L 16)) (.N (.L 16) (.L 8))) (.N (.N (.L 64) (.L 56)) (.N (.L 72) (.L 64)))) (.N (.N (.N (.L 1) (.L 24)) (.N (.L 24) (.L 1))) (.N (.N (.L 72) (.L 64)) (.N (.L 80) (.L 72))))) (.N (.N (.N (.N (.L 1) (.L 8)) (.N (.L 24) (.L 1))) (.N (.N (.L 72) (.L 1)) (.N (.L 80) (.L 72)))) (.N (.N (.N (.L 88) (.L 80)) (.N (.L 96) (.L 88))) (.N (.N (.L 80) (.L 72)) (.N (.L 88) (.L 80))))))
lemma wf_treeS3_6 : treeS3_6.wf 6 = true := rfl
lemma chk_treeS3_6 : checkCube (okPerc 3) treeS3_6 [] = true := rfl
lemma cnt_treeS3_6 : countE 1 treeS3_6 = 10 := rfl

def treeL6 : BTree := .N (.N (.N (.N (.N (.N (.L 98306) (.L 131592)) (.N (.L 199712) (.L 163842))) (.N (.N (.L 199688) (.L 163842)) (.N (.L 232984) (.L 199696)))) (.N (.N (.N (.L 133128) (.L 166416)) (.N (.L 233000) (.L 199712))) (.N (.N (.L 232961) (.L 199688)) (.N (.L 266272) (.L 232984))))) (.N (.N (.N (.N (.L 332872) (.L 366160)) (.N (.L 299584) (.L 332872))) (.N (.N (.L 299584) (.L 332872)) (.N (.L 332801) (.L 366088)))) (.N (.N (.N (.L 366160) (.L 399448)) (.N (.L 332872) (.L 366160))) (.N (.N (.L 332872) (.L 366160)) (.N (.L 366120) (.L 399361)))))) (.N (.N (.N (.N (.N (.L 66056) (.L 166432)) (.N (.L 233008) (.L 199720))) (.N (.N (.L 232976) (.L 199704)) (.N (.L 266280) (.L 232992)))) (.N (.N (.N (.L 98306) (.L 199704)) (.N (.L 266296) (.L 233008))) (.N (.N (.L 266248) (.L 232961)) (.N (.L 299568) (.L 266280))))) (.N (.N (.N (.N (.L 3) (.L 332872)) (.N (.L 266296) (.L 299584))) (.N (.N (.L 266296) (.L 299584)) (.N (.L 299568) (.L 332801)))) (.N (.N (.N (.L 332872) (.L 366160)) (.N (.L 299584) (.L 332872))) (.N (.N (.L 299584) (.L 332872)) (.N (.L 332856) (.L 366128))))))
lemma wf_treeL6 : treeL6.wf 6 = true := rfl
lemma chk_treeL6 : checkCube ok3 treeL6 [] = true := rfl
lemma cnt_treeL6_1 : countE 1 treeL6 = 5 := rfl
lemma cnt_treeL6_2 : countE 2 treeL6 = 4 := rfl
lemma cnt_treeL6_3 : countE 3 treeL6 = 1 := rfl

def treeS4_6 : BTree := .N (.N (.N (.N (.N (.N (.L 32) (.L 40)) (.N (.L 8) (.L 1))) (.N (.N (.L 1) (.L 32)) (.N (.L 16) (.L 24)))) (.N (.N (.N (.L 40) (.L 48)) (.N (.L 1) (.L 40))) (.N (.N (.L 32) (.L 40)) (.N (.L 24) (.L 32))))) (.N (.N (.N (.N (.L 24) (.L 32)) (.N (.L 1) (.L 24))) (.N (.N (.L 16) (.L 24)) (.N (.L 8) (.L 1)))) (.N (.N (.N (.L 1) (.L 40)) (.N (.L 8) (.L 32))) (.N (.N (.L 8) (.L 1)) (.N (.L 1) (.L 24)))))) (.N (.N (.N (.N (.N (.L 24) (.L 1)) (.N (.L 1) (.L 8))) (.N (.N (.L 16) (.L 8)) (.N (.L 8) (.L 1)))) (.N (.N (.N (.L 32) (.L 40)) (.N (.L 24) (.L 32))) (.N (.N (.L 24) (.L 1)) (.N (.L 1) (.L 24))))) (.N (.N (.N (.N (.L 1) (.L 24)) (.N (.L 8) (.L 16))) (.N (.N (.L 8) (.L 1)) (.N (.L 1) (.L 8)))) (.N (.N (.N (.L 24) (.L 32)) (.N (.L 16) (.L 1))) (.N (.N (.L 1) (.L 8)) (.N (.L 8) (.L 16))))))
lemma wf_treeS4_6 : treeS4_6.wf 6 = true := rfl
lemma chk_treeS4_6 : checkCube (okPerc 4) treeS4_6 [] = true := rfl
lemma cnt_treeS4_6 : countE 1 treeS4_6 = 18 := rfl

def treeL4 : BTree := .N (.N (.N (.N (.L 10649602) (.L 12782600)) (.N (.L 12782600) (.L 14913025))) (.N (.N (.L 8520200) (.L 10649602)) (.N (.L 4) (.L 12782600)))) (.N (.N (.N (.L 8520200) (.L 10649602)) (.N (.L 6291459) (.L 12782600))) (.N (.N (.L 6291459) (.L 8520200)) (.N (.L 4227592) (.L 6291459))))
lemma wf_treeL4 : treeL4.wf 4 = true := rfl
lemma chk_treeL4 : checkCube ok4 treeL4 [] = true := rfl
lemma cnt_treeL4_1 : countE 1 treeL4 = 1 := rfl
lemma cnt_treeL4_2 : countE 2 treeL4 = 3 := rfl
lemma cnt_treeL4_3 : countE 3 treeL4 = 3 := rfl
lemma cnt_treeL4_4 : countE 4 treeL4 = 1 := rfl

def q8_s0 : BTree := .N (.N (.N (.N (.N (.N (.L 4) (.L 61782104)) (.N (.L 42608792) (.L 63913168))) (.N (.N (.L 4227592) (.L 63913088)) (.N (.L 49000112) (.L 66043592)))) (.N (.N (.N (.L 57521720) (.L 63913104)) (.N (.L 59652256) (.L 66043592))) (.N (.N (.L 55391296) (.L 66043528)) (.N (.L 57521832) (.L 68174016))))) (.N (.N (.N (.N (.L 8520200) (.L 63897602)) (.N (.L 44739232) (.L 66043592))) (.N (.N (.L 6291459) (.L 66043528)) (.N (.L 46869672) (.L 68174016)))) (.N (.N (.N (.L 59652240) (.L 66043560)) (.N (.L 61782696) (.L 68174016))) (.N (.N (.L 57521816) (.L 68173984)) (.N (.L 59652272) (.L 70304440)))))) (.N (.N (.N (.N (.N (.L 12782632) (.L 57521744)) (.N (.L 36217408) (.L 59652168))) (.N (.N (.L 6291459) (.L 59652152)) (.N (.L 34086920) (.L 61782529)))) (.N (.N (.N (.L 55391280) (.L 59652168)) (.N (.L 57521720) (.L 61782529))) (.N (.N (.L 53260824) (.L 61782592)) (.N (.L 55391233) (.L 63913000))))) (.N (.N (.N (.N (.L 10649602) (.L 66043544)) (.N (.L 34086984) (.L 68173984))) (.N (.N (.L 8520200) (.L 68173968)) (.N (.L 31948802) (.L 70304408)))) (.N (.N (.N (.L 57521736) (.L 68173984)) (.N (.L 59652176) (.L 70304424))) (.N (.N (.L 55391296) (.L 70304408)) (.N (.L 57521672) (.L 72434848))))))
def q8_s1 : BTree := .N (.N (.N (.N (.N (.N (.L 8520200) (.L 63913104)) (.N (.L 27688962) (.L 66043608))) (.N (.N (.L 6291459) (.L 66043528)) (.N (.L 51130552) (.L 68174032)))) (.N (.N (.N (.L 27688962) (.L 66043544)) (.N (.L 46869672) (.L 68174032))) (.N (.N (.L 40478216) (.L 68173825)) (.N (.L 49000112) (.L 70304456))))) (.N (.N (.N (.N (.L 40478352) (.L 66043560)) (.N (.L 42608792) (.L 68174032))) (.N (.N (.L 42608792) (.L 68173984)) (.N (.L 49000112) (.L 70304456)))) (.N (.N (.N (.L 44739224) (.L 68174000)) (.N (.L 46869664) (.L 70304456))) (.N (.N (.L 44739232) (.L 70304424)) (.N (.L 49000104) (.L 72434880)))))) (.N (.N (.N (.N (.N (.L 17042976) (.L 21270568)) (.N (.L 25559560) (.L 23068675))) (.N (.N (.L 19173912) (.L 61782576)) (.N (.L 31956496) (.L 63912984)))) (.N (.N (.N (.L 25559560) (.L 23068675)) (.N (.L 27688962) (.L 29826056))) (.N (.N (.L 38347792) (.L 63912984)) (.N (.L 36216840) (.L 66043424))))) (.N (.N (.N (.N (.L 19173416) (.L 68173984)) (.N (.L 27688962) (.L 70304424))) (.N (.N (.L 21304368) (.L 70304312)) (.N (.L 29824520) (.L 72434689)))) (.N (.N (.N (.L 42608720) (.L 70304424)) (.N (.L 40478296) (.L 72434864))) (.N (.N (.L 40478264) (.L 72434689)) (.N (.L 38338562) (.L 74565160))))))
def q8_s2 : BTree := .N (.N (.N (.N (.N (.N (.L 66043496) (.L 63897602)) (.N (.L 68173968) (.L 66043608))) (.N (.N (.L 68173936) (.L 66043512)) (.N (.L 70304424) (.L 68174032)))) (.N (.N (.N (.L 68173825) (.L 66043576)) (.N (.L 70304408) (.L 68174032))) (.N (.N (.L 70304328) (.L 68174000)) (.N (.L 72434848) (.L 70304456))))) (.N (.N (.N (.N (.L 68173952) (.L 70304392)) (.N (.L 70304392) (.L 72434896))) (.N (.N (.L 70304376) (.L 72434689)) (.N (.L 72434848) (.L 74565320)))) (.N (.N (.N (.L 70304392) (.L 72434864)) (.N (.L 72434689) (.L 74565320))) (.N (.N (.L 72434832) (.L 74565288)) (.N (.L 74565272) (.L 76695553)))))) (.N (.N (.N (.N (.N (.L 51130464) (.L 55390808)) (.N (.L 53260936) (.L 61782736))) (.N (.N (.L 48999528) (.L 57507842)) (.N (.L 51130512) (.L 63913160)))) (.N (.N (.N (.L 53260808) (.L 57521856)) (.N (.L 55391328) (.L 59652296))) (.N (.N (.L 51118082) (.L 59652280)) (.N (.L 53260808) (.L 61782720))))) (.N (.N (.N (.N (.L 53260904) (.L 68173984)) (.N (.L 55391360) (.L 70304456))) (.N (.N (.L 51130480) (.L 70304408)) (.N (.L 53260936) (.L 72434880)))) (.N (.N (.N (.L 55391233) (.L 70304440)) (.N (.L 57521752) (.L 72434880))) (.N (.N (.L 53260872) (.L 72434864)) (.N (.L 55391233) (.L 74565304))))))
def q8_s3 : BTree := .N (.N (.N (.N (.N (.N (.L 68173936) (.L 66043544)) (.N (.L 70304392) (.L 68174048))) (.N (.N (.L 70304376) (.L 68173968)) (.N (.L 72434864) (.L 70304472)))) (.N (.N (.N (.L 70304264) (.L 68174016)) (.N (.L 72434848) (.L 70304472))) (.N (.N (.L 72434689) (.L 70304440)) (.N (.L 74565288) (.L 72434896))))) (.N (.N (.N (.N (.L 70304392) (.L 72434864)) (.N (.L 72434689) (.L 74565336))) (.N (.N (.L 72434832) (.L 74565288)) (.N (.L 74565288) (.L 76695760)))) (.N (.N (.N (.L 72434832) (.L 74565304)) (.N (.L 74565272) (.L 76695760))) (.N (.N (.L 74565272) (.L 76695728)) (.N (.L 76695712) (.L 78826184)))))) (.N (.N (.N (.N (.N (.L 25563176) (.L 23068675)) (.N (.L 49000064) (.L 59652312))) (.N (.N (.L 44739184) (.L 59652216)) (.N (.L 46869640) (.L 61782736)))) (.N (.N (.N (.L 27688962) (.L 55391432)) (.N (.L 46869608) (.L 57521872))) (.N (.N (.L 42608136) (.L 61782720)) (.N (.L 44728322) (.L 63913160))))) (.N (.N (.N (.N (.L 27688962) (.L 70304424)) (.N (.L 51130488) (.L 72434896))) (.N (.N (.L 46869624) (.L 72434848)) (.N (.L 49000064) (.L 74565320)))) (.N (.N (.N (.L 44739160) (.L 72434880)) (.N (.L 49000048) (.L 74565320))) (.N (.N (.L 46869600) (.L 74565304)) (.N (.L 49000040) (.L 76695744))))))
lemma h8_0 : checkCube ok4 q8_s0 [q8_s1, q8_s2] = true := rfl
lemma h8_1 : checkCube ok4 q8_s1 [q8_s0, q8_s3] = true := rfl
lemma h8_2 : checkCube ok4 q8_s2 [q8_s3, q8_s0] = true := rfl
lemma h8_3 : checkCube ok4 q8_s3 [q8_s2, q8_s1] = true := rfl
def treeL8 : BTree := .N (.N (q8_s0) (q8_s1)) (.N (q8_s2) (q8_s3))
lemma wf_treeL8 : treeL8.wf 8 = true := rfl
lemma chk_treeL8 : checkCube ok4 treeL8 [] = true := checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (h8_0) (h8_1)) (checkCube_N ok4 _ _ _ (h8_2) (h8_3))
lemma cnt_treeL8_1 : countE 1 treeL8 = 14 := rfl
lemma cnt_treeL8_2 : countE 2 treeL8 = 14 := rfl
lemma cnt_treeL8_3 : countE 3 treeL8 = 6 := rfl
lemma cnt_treeL8_4 : countE 4 treeL8 = 1 := rfl

def q12_s0 : BTree := .N (.N (.N (.N (.N (.N (.L 4) (.L 12782616)) (.N (.L 76695832) (.L 70304512))) (.N (.N (.L 89478472) (.L 91608912)) (.N (.L 87348032) (.L 89478472)))) (.N (.N (.N (.L 93739352) (.L 68174032)) (.N (.L 91608912) (.L 72434952))) (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 106521992) (.L 108652432))))) (.N (.N (.N (.N (.L 4227592) (.L 6291459)) (.N (.L 108652432) (.L 106521992))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312)))) (.N (.N (.N (.L 104391552) (.L 102261112)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872)))))) (.N (.N (.N (.N (.N (.L 72434856) (.L 70304416)) (.N (.L 78826272) (.L 72434936))) (.N (.N (.L 91608912) (.L 93739352)) (.N (.L 89478472) (.L 91608912)))) (.N (.N (.N (.L 95869792) (.L 72434904)) (.N (.L 93739352) (.L 74565376))) (.N (.N (.L 102261112) (.L 104391552)) (.N (.L 104391552) (.L 106521992))))) (.N (.N (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752)))) (.N (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))))))
def q12_s1 : BTree := .N (.N (.N (.N (.N (.N (.L 76695832) (.L 61782752)) (.N (.L 87348032) (.L 85217592))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 106521992) (.L 108652432)))) (.N (.N (.N (.L 91608912) (.L 70304472)) (.N (.L 89478472) (.L 83087152))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 108652432) (.L 110782872))))) (.N (.N (.N (.N (.L 87348032) (.L 85217592)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752)))) (.N (.N (.N (.L 102261112) (.L 100130672)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 110782872) (.L 112913312)))))) (.N (.N (.N (.N (.N (.L 78826272) (.L 72434920)) (.N (.L 89478472) (.L 87348032))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 104391552) (.L 106521992)))) (.N (.N (.N (.L 93739352) (.L 74565344)) (.N (.L 91608912) (.L 85217592))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 106521992) (.L 108652432))))) (.N (.N (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 115043752) (.L 117174192)))) (.N (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752))))))
def q12_s2 : BTree := .N (.N (.N (.N (.N (.N (.L 85217592) (.L 70304257)) (.N (.L 83087152) (.L 76695832))) (.N (.N (.L 91608912) (.L 93739352)) (.N (.L 89478472) (.L 91608912)))) (.N (.N (.N (.L 95869792) (.L 72434904)) (.N (.L 93739352) (.L 78826272))) (.N (.N (.L 102261112) (.L 104391552)) (.N (.L 104391552) (.L 106521992))))) (.N (.N (.N (.N (.L 87348032) (.L 72434904)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872)))) (.N (.N (.N (.L 102261112) (.L 100130672)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 106521992) (.L 108652432)))))) (.N (.N (.N (.N (.N (.L 87348032) (.L 72434840)) (.N (.L 85217592) (.L 78826272))) (.N (.N (.L 93739352) (.L 95869792)) (.N (.L 91608912) (.L 93739352)))) (.N (.N (.N (.L 98000232) (.L 74565344)) (.N (.L 95869792) (.L 80956712))) (.N (.N (.L 100130672) (.L 102261112)) (.N (.L 102261112) (.L 104391552))))) (.N (.N (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312)))) (.N (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 106521992) (.L 108652432))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872))))))
def q12_s3 : BTree := .N (.N (.N (.N (.N (.N (.L 87348032) (.L 72434920)) (.N (.L 89478472) (.L 87348032))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 108652432) (.L 110782872)))) (.N (.N (.N (.L 93739352) (.L 74565121)) (.N (.L 91608912) (.L 85217592))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 110782872) (.L 112913312))))) (.N (.N (.N (.N (.L 89478472) (.L 83087152)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 110782872) (.L 112913312)))) (.N (.N (.N (.L 100130672) (.L 98000232)) (.N (.L 102261112) (.L 100130672))) (.N (.N (.L 115043752) (.L 117174192)) (.N (.L 112913312) (.L 115043752)))))) (.N (.N (.N (.N (.N (.L 89478472) (.L 74565360)) (.N (.L 91608912) (.L 89478472))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 106521992) (.L 108652432)))) (.N (.N (.N (.L 95869792) (.L 76695800)) (.N (.L 93739352) (.L 87348032))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 108652432) (.L 110782872))))) (.N (.N (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752)))) (.N (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 110782872) (.L 112913312))))))
def q12_s4 : BTree := .N (.N (.N (.N (.N (.N (.L 76695832) (.L 51130544)) (.N (.L 78826272) (.L 68174072))) (.N (.N (.L 87348032) (.L 89478472)) (.N (.L 85217592) (.L 87348032)))) (.N (.N (.N (.L 95869792) (.L 70304456)) (.N (.L 93739352) (.L 72434944))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872))))) (.N (.N (.N (.N (.L 78826272) (.L 70304504)) (.N (.L 110782872) (.L 108652432))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752)))) (.N (.N (.N (.L 106521992) (.L 104391552)) (.N (.L 108652432) (.L 106521992))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312)))))) (.N (.N (.N (.N (.N (.L 78826272) (.L 72434856)) (.N (.L 80956712) (.L 74565360))) (.N (.N (.L 89478472) (.L 91608912)) (.N (.L 87348032) (.L 89478472)))) (.N (.N (.N (.L 98000232) (.L 74565121)) (.N (.L 95869792) (.L 76695800))) (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 106521992) (.L 108652432))))) (.N (.N (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 115043752) (.L 117174192)))) (.N (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752))))))
def q12_s5 : BTree := .N (.N (.N (.N (.N (.N (.L 78826272) (.L 63913192)) (.N (.L 89478472) (.L 87348032))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 108652432) (.L 110782872)))) (.N (.N (.N (.L 93739352) (.L 72434912)) (.N (.L 91608912) (.L 85217592))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 110782872) (.L 112913312))))) (.N (.N (.N (.N (.L 89478472) (.L 87348032)) (.N (.L 108652432) (.L 106521992))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 115043752) (.L 117174192)))) (.N (.N (.N (.L 104391552) (.L 102261112)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 115043752) (.L 117174192)) (.N (.L 112913312) (.L 115043752)))))) (.N (.N (.N (.N (.N (.L 80956712) (.L 74565360)) (.N (.L 91608912) (.L 89478472))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 106521992) (.L 108652432)))) (.N (.N (.N (.L 95869792) (.L 76695784)) (.N (.L 93739352) (.L 87348032))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 108652432) (.L 110782872))))) (.N (.N (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 115043752) (.L 117174192))) (.N (.N (.L 115043752) (.L 117174192)) (.N (.L 117174192) (.L 119304632)))) (.N (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 115043752) (.L 117174192))))))
def q12_s6 : BTree := .N (.N (.N (.N (.N (.N (.L 83087152) (.L 72434872)) (.N (.L 80956712) (.L 78826272))) (.N (.N (.L 89478472) (.L 91608912)) (.N (.L 87347713) (.L 89478472)))) (.N (.N (.N (.L 98000232) (.L 74565344)) (.N (.L 95869792) (.L 80956712))) (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 106521992) (.L 108652432))))) (.N (.N (.N (.N (.L 85217592) (.L 74565376)) (.N (.L 108652432) (.L 106521992))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312)))) (.N (.N (.N (.L 104391552) (.L 102261112)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872)))))) (.N (.N (.N (.N (.N (.L 85217592) (.L 74565344)) (.N (.L 87348032) (.L 80956712))) (.N (.N (.L 91608912) (.L 93739352)) (.N (.L 89478472) (.L 91608912)))) (.N (.N (.N (.L 100130672) (.L 76695784)) (.N (.L 98000232) (.L 83087152))) (.N (.N (.L 102261112) (.L 104391552)) (.N (.L 104391552) (.L 106521992))))) (.N (.N (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752)))) (.N (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))))))
def q12_s7 : BTree := .N (.N (.N (.N (.N (.N (.L 85217592) (.L 83087152)) (.N (.L 91608912) (.L 89478472))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 110782872) (.L 112913312)))) (.N (.N (.N (.L 95869792) (.L 85217592)) (.N (.L 93739352) (.L 87348032))) (.N (.N (.L 115043752) (.L 117174192)) (.N (.L 112913312) (.L 115043752))))) (.N (.N (.N (.N (.L 87348032) (.L 85217592)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 115043752) (.L 117174192)) (.N (.L 112913312) (.L 115043752)))) (.N (.N (.N (.L 102261112) (.L 100130672)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 117174192) (.L 119304632)) (.N (.L 115043752) (.L 117174192)))))) (.N (.N (.N (.N (.N (.L 87348032) (.L 85217592)) (.N (.L 93739352) (.L 91608912))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 108652432) (.L 110782872)))) (.N (.N (.N (.L 98000232) (.L 87348032)) (.N (.L 95869792) (.L 89478472))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 110782872) (.L 112913312))))) (.N (.N (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 115043752) (.L 117174192)))) (.N (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))) (.N (.N (.L 115043752) (.L 117174192)) (.N (.L 112913312) (.L 115043752))))))
def q12_s8 : BTree := .N (.N (.N (.N (.N (.N (.L 93739352) (.L 55391424)) (.N (.L 91608912) (.L 68174072))) (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 102261112) (.L 104391552)))) (.N (.N (.N (.L 95869792) (.L 70304472)) (.N (.L 93739352) (.L 72434944))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872))))) (.N (.N (.N (.N (.L 95869792) (.L 63913192)) (.N (.L 110782872) (.L 108652432))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752)))) (.N (.N (.N (.L 106521992) (.L 104391552)) (.N (.L 108652432) (.L 106521992))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312)))))) (.N (.N (.N (.N (.N (.L 95869792) (.L 72434888)) (.N (.L 93739352) (.L 74565360))) (.N (.N (.L 102261112) (.L 104391552)) (.N (.L 100130672) (.L 102261112)))) (.N (.N (.N (.L 98000232) (.L 74565344)) (.N (.L 95869792) (.L 76695800))) (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 106521992) (.L 108652432))))) (.N (.N (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 115043752) (.L 117174192)))) (.N (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752))))))
def q12_s9 : BTree := .N (.N (.N (.N (.N (.N (.L 91608912) (.L 63913192)) (.N (.L 89478472) (.L 83087152))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 104391552) (.L 106521992)))) (.N (.N (.N (.L 93739352) (.L 72434912)) (.N (.L 91608912) (.L 80956712))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))))) (.N (.N (.N (.N (.L 93739352) (.L 83087152)) (.N (.L 108652432) (.L 106521992))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 115043752) (.L 117174192)))) (.N (.N (.N (.L 104391552) (.L 102261112)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752)))))) (.N (.N (.N (.N (.N (.L 93739352) (.L 74565360)) (.N (.L 91608912) (.L 85217592))) (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 102261112) (.L 104391552)))) (.N (.N (.N (.L 95869792) (.L 76695784)) (.N (.L 93739352) (.L 83087152))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872))))) (.N (.N (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 115043752) (.L 117174192))) (.N (.N (.L 115043752) (.L 117174192)) (.N (.L 117174192) (.L 119304632)))) (.N (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 115043752) (.L 117174192))))))
def q12_s10 : BTree := .N (.N (.N (.N (.N (.N (.L 95869792) (.L 72434888)) (.N (.L 93739352) (.L 74565392))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 104391552) (.L 106521992)))) (.N (.N (.N (.L 98000232) (.L 74565344)) (.N (.L 95869792) (.L 76695832))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 106521992) (.L 108652432))))) (.N (.N (.N (.N (.L 98000232) (.L 74565360)) (.N (.L 108652432) (.L 106521992))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312)))) (.N (.N (.N (.L 104391552) (.L 102261112)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 108652432) (.L 110782872)))))) (.N (.N (.N (.N (.N (.L 98000232) (.L 74565121)) (.N (.L 95869792) (.L 76695832))) (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 102261112) (.L 104391552)))) (.N (.N (.N (.L 100130672) (.L 76695784)) (.N (.L 98000232) (.L 78826272))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 104391552) (.L 106521992))))) (.N (.N (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752)))) (.N (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))))))
def q12_s11 : BTree := .N (.N (.N (.N (.N (.N (.L 93739352) (.L 74565392)) (.N (.L 95869792) (.L 89478472))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 106521992) (.L 108652432)))) (.N (.N (.N (.L 95869792) (.L 76695816)) (.N (.L 93739352) (.L 87348032))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 108652432) (.L 110782872))))) (.N (.N (.N (.N (.L 95869792) (.L 80956712)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752)))) (.N (.N (.N (.L 102261112) (.L 100130672)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 110782872) (.L 112913312)))))) (.N (.N (.N (.N (.N (.L 95869792) (.L 76695832)) (.N (.L 98000232) (.L 91608912))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 104391552) (.L 106521992)))) (.N (.N (.N (.L 98000232) (.L 78826256)) (.N (.L 95869792) (.L 89478472))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 106521992) (.L 108652432))))) (.N (.N (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 115043752) (.L 117174192)))) (.N (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752))))))
def q12_s12 : BTree := .N (.N (.N (.N (.N (.N (.L 95869792) (.L 57521848)) (.N (.L 93739352) (.L 66043632))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 104391552) (.L 106521992)))) (.N (.N (.N (.L 98000232) (.L 72434896)) (.N (.L 95869792) (.L 74565368))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))))) (.N (.N (.N (.N (.L 98000232) (.L 72434689)) (.N (.L 112913312) (.L 110782872))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 115043752) (.L 117174192)))) (.N (.N (.N (.L 108652432) (.L 106521992)) (.N (.L 110782872) (.L 108652432))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752)))))) (.N (.N (.N (.N (.N (.L 98000232) (.L 74565328)) (.N (.L 95869792) (.L 76695784))) (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 102261112) (.L 104391552)))) (.N (.N (.N (.L 100130672) (.L 76695768)) (.N (.L 98000232) (.L 78826224))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872))))) (.N (.N (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 115043752) (.L 117174192))) (.N (.N (.L 115043752) (.L 117174192)) (.N (.L 117174192) (.L 119304632)))) (.N (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 115043752) (.L 117174192))))))
def q12_s13 : BTree := .N (.N (.N (.N (.N (.N (.L 93739352) (.L 66043632)) (.N (.L 91608912) (.L 85217592))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 106521992) (.L 108652432)))) (.N (.N (.N (.L 95869792) (.L 74565352)) (.N (.L 93739352) (.L 83087152))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752))))) (.N (.N (.N (.N (.L 95869792) (.L 85217592)) (.N (.L 110782872) (.L 108652432))) (.N (.N (.L 115043752) (.L 117174192)) (.N (.L 117174192) (.L 119304632)))) (.N (.N (.N (.L 106521992) (.L 104391552)) (.N (.L 108652432) (.L 106521992))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 115043752) (.L 117174192)))))) (.N (.N (.N (.N (.N (.L 95869792) (.L 76695800)) (.N (.L 93739352) (.L 87348032))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 104391552) (.L 106521992)))) (.N (.N (.N (.L 98000232) (.L 78826224)) (.N (.L 95869792) (.L 85217592))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))))) (.N (.N (.N (.N (.L 115043752) (.L 117174192)) (.N (.L 117174192) (.L 119304632))) (.N (.N (.L 117174192) (.L 119304632)) (.N (.L 119304632) (.L 121435072)))) (.N (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 115043752) (.L 117174192))) (.N (.N (.L 115043752) (.L 117174192)) (.N (.L 117174192) (.L 119304632))))))
def q12_s14 : BTree := .N (.N (.N (.N (.N (.N (.L 98000232) (.L 74565328)) (.N (.L 95869792) (.L 76695800))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 106521992) (.L 108652432)))) (.N (.N (.N (.L 100130672) (.L 76695784)) (.N (.L 98000232) (.L 78826272))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 108652432) (.L 110782872))))) (.N (.N (.N (.N (.L 100130672) (.L 76695800)) (.N (.L 110782872) (.L 108652432))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752)))) (.N (.N (.N (.L 106521992) (.L 104391552)) (.N (.L 108652432) (.L 106521992))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 110782872) (.L 112913312)))))) (.N (.N (.N (.N (.N (.L 100130672) (.L 76695768)) (.N (.L 98000232) (.L 78825985))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 104391552) (.L 106521992)))) (.N (.N (.N (.L 102261112) (.L 78826224)) (.N (.L 100130672) (.L 80956712))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 106521992) (.L 108652432))))) (.N (.N (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 115043752) (.L 117174192)))) (.N (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752))))))
def q12_s15 : BTree := .N (.N (.N (.N (.N (.N (.L 95869792) (.L 80956712)) (.N (.L 98000232) (.L 91608912))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 108652432) (.L 110782872)))) (.N (.N (.N (.L 98000232) (.L 83087152)) (.N (.L 95869792) (.L 89478472))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 110782872) (.L 112913312))))) (.N (.N (.N (.N (.L 98000232) (.L 83087152)) (.N (.L 108652432) (.L 106521992))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 115043752) (.L 117174192)))) (.N (.N (.N (.L 104391552) (.L 102261112)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 115043752) (.L 117174192)) (.N (.L 112913312) (.L 115043752)))))) (.N (.N (.N (.N (.N (.L 98000232) (.L 83087152)) (.N (.L 100130672) (.L 93739352))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 106521992) (.L 108652432)))) (.N (.N (.N (.L 100130672) (.L 85217592)) (.N (.L 98000232) (.L 91608912))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 108652432) (.L 110782872))))) (.N (.N (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 115043752) (.L 117174192))) (.N (.N (.L 115043752) (.L 117174192)) (.N (.L 117174192) (.L 119304632)))) (.N (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 115043752) (.L 117174192))))))
def q12_s16 : BTree := .N (.N (.N (.N (.N (.N (.L 34087032) (.L 19173920)) (.N (.L 74565392) (.L 27694088))) (.N (.N (.L 78826272) (.L 80956712)) (.N (.L 76695832) (.L 38338562)))) (.N (.N (.N (.L 91608912) (.L 61782088)) (.N (.L 89478472) (.L 63897602))) (.N (.N (.L 102261112) (.L 104391552)) (.N (.L 104391552) (.L 106521992))))) (.N (.N (.N (.N (.L 6291459) (.L 17043496)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872)))) (.N (.N (.N (.L 102261112) (.L 100130672)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 106521992) (.L 108652432)))))) (.N (.N (.N (.N (.N (.L 70304384) (.L 68173912)) (.N (.L 76695832) (.L 70304257))) (.N (.N (.L 80956417) (.L 83087152)) (.N (.L 83087152) (.L 85217592)))) (.N (.N (.N (.L 93739352) (.L 70304464)) (.N (.L 91608912) (.L 72434904))) (.N (.N (.L 100130672) (.L 102261112)) (.N (.L 102261112) (.L 104391552))))) (.N (.N (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312)))) (.N (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 106521992) (.L 108652432))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872))))))
def q12_s17 : BTree := .N (.N (.N (.N (.N (.N (.L 46869632) (.L 27694120)) (.N (.L 85217592) (.L 83087152))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 104391552) (.L 106521992)))) (.N (.N (.N (.L 89478472) (.L 63897602)) (.N (.L 87348032) (.L 80956712))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 106521992) (.L 108652432))))) (.N (.N (.N (.N (.L 85217592) (.L 83087152)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312)))) (.N (.N (.N (.L 100130672) (.L 98000232)) (.N (.L 102261112) (.L 100130672))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 108652432) (.L 110782872)))))) (.N (.N (.N (.N (.N (.L 72434689) (.L 70304352)) (.N (.L 87348032) (.L 85217592))) (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 102261112) (.L 104391552)))) (.N (.N (.N (.L 91608912) (.L 72434904)) (.N (.L 89478472) (.L 83087152))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 104391552) (.L 106521992))))) (.N (.N (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752)))) (.N (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))))))
def q12_s18 : BTree := .N (.N (.N (.N (.N (.N (.L 87348032) (.L 59651624)) (.N (.L 85217592) (.L 74565392))) (.N (.N (.L 89478472) (.L 91608912)) (.N (.L 87348032) (.L 89478472)))) (.N (.N (.N (.L 93739352) (.L 70304480)) (.N (.L 91608912) (.L 76695832))) (.N (.N (.L 100130672) (.L 102261112)) (.N (.L 102261112) (.L 104391552))))) (.N (.N (.N (.N (.L 89478472) (.L 70304448)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 106521992) (.L 108652432)))) (.N (.N (.N (.L 100130672) (.L 98000232)) (.N (.L 102261112) (.L 100130672))) (.N (.N (.L 102261112) (.L 104391552)) (.N (.L 104391552) (.L 106521992)))))) (.N (.N (.N (.N (.N (.L 89478472) (.L 66027522)) (.N (.L 87348032) (.L 76695832))) (.N (.N (.L 91608912) (.L 93739352)) (.N (.L 89478472) (.L 91608912)))) (.N (.N (.N (.L 95869792) (.L 72434920)) (.N (.L 93739352) (.L 78826272))) (.N (.N (.L 98000232) (.L 100130672)) (.N (.L 100130672) (.L 102261112))))) (.N (.N (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 106521992) (.L 108652432))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872)))) (.N (.N (.N (.L 102261112) (.L 104391552)) (.N (.L 104391552) (.L 106521992))) (.N (.N (.L 104391169) (.L 106521992)) (.N (.L 106521992) (.L 108652432))))))
def q12_s19 : BTree := .N (.N (.N (.N (.N (.N (.L 89478472) (.L 70304368)) (.N (.L 91608912) (.L 85217592))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 106521992) (.L 108652432)))) (.N (.N (.N (.L 91608912) (.L 72434920)) (.N (.L 93739352) (.L 83087152))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 108652432) (.L 110782872))))) (.N (.N (.N (.N (.L 91608912) (.L 80956417)) (.N (.L 102261112) (.L 100130672))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 108652432) (.L 110782872)))) (.N (.N (.N (.L 98000232) (.L 95869792)) (.N (.L 100130672) (.L 97999873))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 110782872) (.L 112913312)))))) (.N (.N (.N (.N (.N (.L 91608912) (.L 72434808)) (.N (.L 93739352) (.L 87348032))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 104391552) (.L 106521992)))) (.N (.N (.N (.L 93739352) (.L 74565360)) (.N (.L 95869792) (.L 85217592))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 106521992) (.L 108652432))))) (.N (.N (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312)))) (.N (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 106521992) (.L 108652432))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 108652432) (.L 110782872))))))
def q12_s20 : BTree := .N (.N (.N (.N (.N (.N (.L 74565392) (.L 23401480)) (.N (.L 76695816) (.L 25165827))) (.N (.N (.L 80956712) (.L 83087152)) (.N (.L 78825985) (.L 40478216)))) (.N (.N (.N (.L 93739352) (.L 63913152)) (.N (.L 91608912) (.L 66043592))) (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 106521992) (.L 108652432))))) (.N (.N (.N (.N (.L 76695832) (.L 70304512)) (.N (.L 108652432) (.L 106521992))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312)))) (.N (.N (.N (.L 104391552) (.L 102261112)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872)))))) (.N (.N (.N (.N (.N (.L 76695832) (.L 70304400)) (.N (.L 78825985) (.L 72434824))) (.N (.N (.L 83087152) (.L 85217592)) (.N (.L 85217592) (.L 87348032)))) (.N (.N (.N (.L 95869792) (.L 72434888)) (.N (.L 93739352) (.L 74565328))) (.N (.N (.L 102261112) (.L 104391552)) (.N (.L 104391552) (.L 106521992))))) (.N (.N (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752)))) (.N (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))))))
def q12_s21 : BTree := .N (.N (.N (.N (.N (.N (.L 76695832) (.L 25165827)) (.N (.L 87348032) (.L 85217592))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 106521992) (.L 108652432)))) (.N (.N (.N (.L 91608912) (.L 66043576)) (.N (.L 89478472) (.L 83087152))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 108652432) (.L 110782872))))) (.N (.N (.N (.N (.L 87348032) (.L 85217592)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752)))) (.N (.N (.N (.L 102261112) (.L 100130672)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 110782872) (.L 112913312)))))) (.N (.N (.N (.N (.N (.L 78826272) (.L 72434856)) (.N (.L 89478472) (.L 87348032))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 104391552) (.L 106521992)))) (.N (.N (.N (.L 93739352) (.L 74565328)) (.N (.L 91608912) (.L 85217592))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 106521992) (.L 108652432))))) (.N (.N (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 115043752) (.L 117174192)))) (.N (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752))))))
def q12_s22 : BTree := .N (.N (.N (.N (.N (.N (.L 85217592) (.L 25165827)) (.N (.L 83087152) (.L 76695832))) (.N (.N (.L 87348032) (.L 89478472)) (.N (.L 85217592) (.L 87348032)))) (.N (.N (.N (.L 95869792) (.L 72434920)) (.N (.L 93739352) (.L 78826272))) (.N (.N (.L 102261112) (.L 104391552)) (.N (.L 104391552) (.L 106521992))))) (.N (.N (.N (.N (.L 87348032) (.L 72434952)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872)))) (.N (.N (.N (.L 102261112) (.L 100130672)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 106521992) (.L 108652432)))))) (.N (.N (.N (.N (.N (.L 87348032) (.L 70304488)) (.N (.L 85217592) (.L 78826272))) (.N (.N (.L 89478472) (.L 91608912)) (.N (.L 87348032) (.L 89478472)))) (.N (.N (.N (.L 98000232) (.L 74565360)) (.N (.L 95869792) (.L 80956712))) (.N (.N (.L 100130672) (.L 102261112)) (.N (.L 102261112) (.L 104391552))))) (.N (.N (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312)))) (.N (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 106521992) (.L 108652432))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872))))))
def q12_s23 : BTree := .N (.N (.N (.N (.N (.N (.L 87348032) (.L 80956712)) (.N (.L 89478472) (.L 87348032))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 108652432) (.L 110782872)))) (.N (.N (.N (.L 93739352) (.L 83087152)) (.N (.L 91608912) (.L 85217592))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 110782872) (.L 112913312))))) (.N (.N (.N (.N (.L 89478472) (.L 83087152)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 110782872) (.L 112913312)))) (.N (.N (.N (.L 100130672) (.L 98000232)) (.N (.L 102261112) (.L 100130672))) (.N (.N (.L 115043752) (.L 117174192)) (.N (.L 112913312) (.L 115043752)))))) (.N (.N (.N (.N (.N (.L 89478472) (.L 83087152)) (.N (.L 91608912) (.L 89478472))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 106521992) (.L 108652432)))) (.N (.N (.N (.L 95869792) (.L 85217592)) (.N (.L 93739352) (.L 87348032))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 108652432) (.L 110782872))))) (.N (.N (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752)))) (.N (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 110782872) (.L 112913312))))))
def q12_s24 : BTree := .N (.N (.N (.N (.N (.N (.L 91608912) (.L 53260856)) (.N (.L 89478472) (.L 55391296))) (.N (.N (.L 102261112) (.L 104391552)) (.N (.L 100130672) (.L 102261112)))) (.N (.N (.N (.L 93739352) (.L 63913136)) (.N (.L 91608912) (.L 66043576))) (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 106521992) (.L 108652432))))) (.N (.N (.N (.N (.L 93739352) (.L 66043632)) (.N (.L 108652432) (.L 106521992))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312)))) (.N (.N (.N (.L 104391552) (.L 102261112)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872)))))) (.N (.N (.N (.N (.N (.L 93739352) (.L 70304464)) (.N (.L 91608912) (.L 72434904))) (.N (.N (.L 100130672) (.L 102261112)) (.N (.L 98000232) (.L 100130672)))) (.N (.N (.N (.L 95869792) (.L 72434904)) (.N (.L 93739352) (.L 74565344))) (.N (.N (.L 102261112) (.L 104391552)) (.N (.L 104391552) (.L 106521992))))) (.N (.N (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752)))) (.N (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))))))
def q12_s25 : BTree := .N (.N (.N (.N (.N (.N (.L 89478472) (.L 51118082)) (.N (.L 87348032) (.L 80956712))) (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 102261112) (.L 104391552)))) (.N (.N (.N (.L 91608912) (.L 66043560)) (.N (.L 89478145) (.L 78826272))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872))))) (.N (.N (.N (.N (.L 91608912) (.L 80956712)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752)))) (.N (.N (.N (.L 102261112) (.L 100130672)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312)))))) (.N (.N (.N (.N (.N (.L 91608912) (.L 72434904)) (.N (.L 89478472) (.L 83087152))) (.N (.N (.L 102261112) (.L 104391552)) (.N (.L 100130305) (.L 102261112)))) (.N (.N (.N (.L 93739352) (.L 74565344)) (.N (.L 91608912) (.L 80956712))) (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 106521992) (.L 108652432))))) (.N (.N (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 115043752) (.L 117174192)))) (.N (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752))))))
def q12_s26 : BTree := .N (.N (.N (.N (.N (.N (.L 93739352) (.L 66043536)) (.N (.L 91608912) (.L 72434952))) (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 102261112) (.L 104391552)))) (.N (.N (.N (.L 95869792) (.L 72434920)) (.N (.L 93739352) (.L 74565392))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 104391552) (.L 106521992))))) (.N (.N (.N (.N (.L 95869792) (.L 72434936)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872)))) (.N (.N (.N (.L 102261112) (.L 100130672)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 106521992) (.L 108652432)))))) (.N (.N (.N (.N (.N (.L 95869792) (.L 68174040)) (.N (.L 93739352) (.L 74565392))) (.N (.N (.L 102261112) (.L 104391552)) (.N (.L 100130672) (.L 102261112)))) (.N (.N (.N (.L 98000232) (.L 74565360)) (.N (.L 95869792) (.L 76695832))) (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 102261112) (.L 104391552))))) (.N (.N (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312)))) (.N (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 106521992) (.L 108652432))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872))))))
def q12_s27 : BTree := .N (.N (.N (.N (.N (.N (.L 91608912) (.L 72434952)) (.N (.L 93739352) (.L 87348032))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 104391552) (.L 106521992)))) (.N (.N (.N (.L 93739352) (.L 74565376)) (.N (.L 95869792) (.L 85217592))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 106521992) (.L 108652432))))) (.N (.N (.N (.N (.L 93739352) (.L 78826272)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312)))) (.N (.N (.N (.L 100130672) (.L 98000232)) (.N (.L 102261112) (.L 100130672))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 108652432) (.L 110782872)))))) (.N (.N (.N (.N (.N (.L 93739352) (.L 74565392)) (.N (.L 95869792) (.L 89478472))) (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 102261112) (.L 104391552)))) (.N (.N (.N (.L 95869792) (.L 76695816)) (.N (.L 98000232) (.L 87348032))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 104391552) (.L 106521992))))) (.N (.N (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752)))) (.N (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))))))
def q12_s28 : BTree := .N (.N (.N (.N (.N (.N (.L 93739352) (.L 55391233)) (.N (.L 91608912) (.L 57521672))) (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 102261112) (.L 104391552)))) (.N (.N (.N (.L 95869792) (.L 66043576)) (.N (.L 93739352) (.L 68174016))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872))))) (.N (.N (.N (.N (.L 95869792) (.L 70304504)) (.N (.L 110782872) (.L 108652432))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752)))) (.N (.N (.N (.L 106521992) (.L 104391552)) (.N (.L 108652432) (.L 106521992))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312)))))) (.N (.N (.N (.N (.N (.L 95869792) (.L 72434904)) (.N (.L 93739352) (.L 74565344))) (.N (.N (.L 102261112) (.L 104391552)) (.N (.L 100130672) (.L 102261112)))) (.N (.N (.N (.L 98000232) (.L 74565344)) (.N (.L 95869792) (.L 76695784))) (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 106521992) (.L 108652432))))) (.N (.N (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 115043752) (.L 117174192)))) (.N (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752))))))
def q12_s29 : BTree := .N (.N (.N (.N (.N (.N (.L 91608912) (.L 57521672)) (.N (.L 89478472) (.L 83087152))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 104391552) (.L 106521992)))) (.N (.N (.N (.L 93739352) (.L 68173825)) (.N (.L 91608912) (.L 80956712))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))))) (.N (.N (.N (.N (.L 93739352) (.L 83087152)) (.N (.L 108652432) (.L 106521992))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 115043752) (.L 117174192)))) (.N (.N (.N (.L 104391552) (.L 102261112)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752)))))) (.N (.N (.N (.N (.N (.L 93739352) (.L 74565344)) (.N (.L 91608912) (.L 85217592))) (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 102261112) (.L 104391552)))) (.N (.N (.N (.L 95869792) (.L 76695784)) (.N (.L 93739352) (.L 83087152))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872))))) (.N (.N (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 115043752) (.L 117174192))) (.N (.N (.L 115043752) (.L 117174192)) (.N (.L 117174192) (.L 119304632)))) (.N (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 115043752) (.L 117174192))))))
def q12_s30 : BTree := .N (.N (.N (.N (.N (.N (.L 95869792) (.L 68173960)) (.N (.L 93739352) (.L 74565121))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 104391552) (.L 106521992)))) (.N (.N (.N (.L 98000232) (.L 74565360)) (.N (.L 95869792) (.L 76695832))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 106521992) (.L 108652432))))) (.N (.N (.N (.N (.L 98000232) (.L 74565376)) (.N (.L 108652432) (.L 106521992))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312)))) (.N (.N (.N (.L 104391552) (.L 102261112)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 108652432) (.L 110782872)))))) (.N (.N (.N (.N (.N (.L 98000232) (.L 72434912)) (.N (.L 95869792) (.L 76695784))) (.N (.N (.L 104391552) (.L 106521992)) (.N (.L 102261112) (.L 104391552)))) (.N (.N (.N (.L 100130672) (.L 76695800)) (.N (.L 98000232) (.L 78826272))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 104391552) (.L 106521992))))) (.N (.N (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752)))) (.N (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 108652432) (.L 110782872))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))))))
def q12_s31 : BTree := .N (.N (.N (.N (.N (.N (.L 93739352) (.L 78826272)) (.N (.L 95869792) (.L 89478472))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 106521992) (.L 108652432)))) (.N (.N (.N (.L 95869792) (.L 80956712)) (.N (.L 93739352) (.L 87348032))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 108652432) (.L 110782872))))) (.N (.N (.N (.N (.L 95869792) (.L 80956712)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752)))) (.N (.N (.N (.L 102261112) (.L 100130672)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 110782872) (.L 112913312)))))) (.N (.N (.N (.N (.N (.L 95869792) (.L 80956712)) (.N (.L 98000232) (.L 91608912))) (.N (.N (.L 106521992) (.L 108652432)) (.N (.L 104391552) (.L 106521992)))) (.N (.N (.N (.L 98000232) (.L 83087152)) (.N (.L 95869792) (.L 89478472))) (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 106521992) (.L 108652432))))) (.N (.N (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752))) (.N (.N (.L 112913312) (.L 115043752)) (.N (.L 115043752) (.L 117174192)))) (.N (.N (.N (.L 108652432) (.L 110782872)) (.N (.L 110782872) (.L 112913312))) (.N (.N (.L 110782872) (.L 112913312)) (.N (.L 112913312) (.L 115043752))))))
def q12_s32 : BTree := .N (.N (.N (.N (.N (.N (.L 8520200) (.L 10650640)) (.N (.L 66043632) (.L 31948802))) (.N (.N (.L 29818882) (.L 27689480)) (.N (.L 85217592) (.L 87348032)))) (.N (.N (.N (.L 63897602) (.L 66043416)) (.N (.L 72434952) (.L 68173904))) (.N (.N (.L 76695832) (.L 70304512)) (.N (.L 87348032) (.L 89478472))))) (.N (.N (.N (.N (.L 6291459) (.L 8521240)) (.N (.L 98000232) (.L 95869792))) (.N (.N (.L 76695832) (.L 25559042)) (.N (.L 100130672) (.L 98000232)))) (.N (.N (.N (.L 66043624) (.L 68174048)) (.N (.L 100130672) (.L 98000232))) (.N (.N (.L 78826272) (.L 72434952)) (.N (.L 102261112) (.L 100130672)))))) (.N (.N (.N (.N (.N (.L 70304416) (.L 59652200)) (.N (.L 80956712) (.L 61782624))) (.N (.N (.L 76695832) (.L 74565392)) (.N (.L 87348032) (.L 89478472)))) (.N (.N (.N (.L 72434856) (.L 68173936)) (.N (.L 83087152) (.L 70304257))) (.N (.N (.L 78826272) (.L 76695832)) (.N (.L 89478472) (.L 91608912))))) (.N (.N (.N (.N (.L 98000232) (.L 61782752)) (.N (.L 100130672) (.L 93739352))) (.N (.N (.L 95869792) (.L 76695832)) (.N (.L 98000232) (.L 95869792)))) (.N (.N (.N (.L 95869792) (.L 70304488)) (.N (.L 102261112) (.L 95869792))) (.N (.N (.L 93739352) (.L 78826272)) (.N (.L 100130672) (.L 98000232))))))
def q12_s33 : BTree := .N (.N (.N (.N (.N (.N (.L 74565392) (.L 44738584)) (.N (.L 76695832) (.L 74565392))) (.N (.N (.L 106521992) (.L 70304512)) (.N (.L 104391552) (.L 89478472)))) (.N (.N (.N (.L 76695832) (.L 68173825)) (.N (.L 78826272) (.L 80956712))) (.N (.N (.L 108652432) (.L 89478472)) (.N (.L 106521992) (.L 91608912))))) (.N (.N (.N (.N (.L 85217592) (.L 83087152)) (.N (.L 95869792) (.L 93739352))) (.N (.N (.L 108652432) (.L 85217592)) (.N (.L 106521992) (.L 95869792)))) (.N (.N (.N (.L 95869792) (.L 93739352)) (.N (.L 98000232) (.L 95869792))) (.N (.N (.L 110782872) (.L 91608912)) (.N (.L 108652432) (.L 98000232)))))) (.N (.N (.N (.N (.N (.L 76695832) (.L 57507842)) (.N (.L 83087152) (.L 76695832))) (.N (.N (.L 104391552) (.L 76695832)) (.N (.L 102261112) (.L 91608912)))) (.N (.N (.N (.L 78826272) (.L 70304376)) (.N (.L 85217592) (.L 83087152))) (.N (.N (.L 106521992) (.L 87348032)) (.N (.L 104391552) (.L 93739352))))) (.N (.N (.N (.N (.L 100130672) (.L 85217592)) (.N (.L 102261112) (.L 91608912))) (.N (.N (.L 106521992) (.L 87348032)) (.N (.L 104391552) (.L 93739352)))) (.N (.N (.N (.L 98000232) (.L 91608912)) (.N (.L 100130672) (.L 93739352))) (.N (.N (.L 108652432) (.L 89478472)) (.N (.L 106521992) (.L 95869792))))))
def q12_s34 : BTree := .N (.N (.N (.N (.N (.N (.L 70304368) (.L 68173928)) (.N (.L 76695832) (.L 74565392))) (.N (.N (.L 76695832) (.L 66027522)) (.N (.L 83087152) (.L 85217592)))) (.N (.N (.N (.L 72434808) (.L 70304384)) (.N (.L 78826272) (.L 76695832))) (.N (.N (.L 78826272) (.L 72434952)) (.N (.L 85217592) (.L 87348032))))) (.N (.N (.N (.N (.L 72434888) (.L 70304464)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 78826272) (.L 68174040)) (.N (.L 106521992) (.L 104391552)))) (.N (.N (.N (.L 74565344) (.L 72434904)) (.N (.L 102261112) (.L 100130672))) (.N (.N (.L 80956712) (.L 74565392)) (.N (.L 104391552) (.L 102261112)))))) (.N (.N (.N (.N (.N (.L 72434840) (.L 70304400)) (.N (.L 83087152) (.L 76695832))) (.N (.N (.L 87348032) (.L 85217592)) (.N (.L 89478472) (.L 87348032)))) (.N (.N (.N (.L 74565121) (.L 72434824)) (.N (.L 85217592) (.L 78826272))) (.N (.N (.L 89478472) (.L 87348032)) (.N (.L 91608912) (.L 89478472))))) (.N (.N (.N (.N (.L 95869792) (.L 72434904)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 93739352) (.L 87348032)) (.N (.L 108652432) (.L 106521992)))) (.N (.N (.N (.L 93739352) (.L 74565121)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 91608912) (.L 89478472)) (.N (.L 106521992) (.L 104391552))))))
def q12_s35 : BTree := .N (.N (.N (.N (.N (.N (.L 76695832) (.L 70304496)) (.N (.L 91608912) (.L 89478472))) (.N (.N (.L 108652432) (.L 72434952)) (.N (.L 106521992) (.L 91608912)))) (.N (.N (.N (.L 78826272) (.L 72434936)) (.N (.L 89478472) (.L 87348032))) (.N (.N (.L 110782872) (.L 91608912)) (.N (.L 108652432) (.L 93739352))))) (.N (.N (.N (.N (.L 83087152) (.L 80956712)) (.N (.L 102261112) (.L 100130672))) (.N (.N (.L 110782872) (.L 83087152)) (.N (.L 108652432) (.L 102261112)))) (.N (.N (.N (.L 98000232) (.L 95869792)) (.N (.L 100130672) (.L 98000232))) (.N (.N (.L 112913312) (.L 93739352)) (.N (.L 110782872) (.L 100130672)))))) (.N (.N (.N (.N (.N (.L 78826272) (.L 72434936)) (.N (.L 93739352) (.L 91608912))) (.N (.N (.L 106521992) (.L 87348032)) (.N (.L 104391552) (.L 93739352)))) (.N (.N (.N (.L 80956712) (.L 74565376)) (.N (.L 91608912) (.L 89478472))) (.N (.N (.L 108652432) (.L 89478472)) (.N (.L 106521992) (.L 91608912))))) (.N (.N (.N (.N (.L 98000232) (.L 83087152)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 108652432) (.L 89478472)) (.N (.L 106521992) (.L 104391552)))) (.N (.N (.N (.L 100130672) (.L 93739352)) (.N (.L 102261112) (.L 100130672))) (.N (.N (.L 110782872) (.L 91608912)) (.N (.L 108652432) (.L 102261112))))))
def q12_s36 : BTree := .N (.N (.N (.N (.N (.N (.L 70304496) (.L 49000088)) (.N (.L 72434936) (.L 51130528))) (.N (.N (.L 72434952) (.L 66043632)) (.N (.L 83087152) (.L 85217592)))) (.N (.N (.N (.L 72434952) (.L 68173984)) (.N (.L 74565392) (.L 70304424))) (.N (.N (.L 74565392) (.L 70304504)) (.N (.L 85217592) (.L 87348032))))) (.N (.N (.N (.N (.L 72434952) (.L 68174064)) (.N (.L 100130672) (.L 98000232))) (.N (.N (.L 74565392) (.L 70304504)) (.N (.L 102261112) (.L 100130672)))) (.N (.N (.N (.L 74565392) (.L 70304504)) (.N (.L 102261112) (.L 100130672))) (.N (.N (.L 76695832) (.L 72434944)) (.N (.L 104391552) (.L 102261112)))))) (.N (.N (.N (.N (.N (.L 80956712) (.L 68173968)) (.N (.L 83087152) (.L 70304257))) (.N (.N (.L 83087152) (.L 76695800)) (.N (.L 85217592) (.L 87348032)))) (.N (.N (.N (.L 83087152) (.L 70304376)) (.N (.L 85217592) (.L 72434816))) (.N (.N (.L 85217592) (.L 78825985)) (.N (.L 87348032) (.L 89478472))))) (.N (.N (.N (.N (.L 100130672) (.L 70304504)) (.N (.L 102261112) (.L 95869792))) (.N (.N (.L 98000232) (.L 74565392)) (.N (.L 100130672) (.L 98000232)))) (.N (.N (.N (.L 98000232) (.L 72434944)) (.N (.L 104391552) (.L 98000232))) (.N (.N (.L 95869792) (.L 76695832)) (.N (.L 102261112) (.L 100130672))))))
def q12_s37 : BTree := .N (.N (.N (.N (.N (.N (.L 76695832) (.L 46858242)) (.N (.L 78826272) (.L 76695832))) (.N (.N (.L 108652432) (.L 68174072)) (.N (.L 106521992) (.L 87348032)))) (.N (.N (.N (.L 78826272) (.L 70304440)) (.N (.L 80956712) (.L 83087152))) (.N (.N (.L 110782872) (.L 91608912)) (.N (.L 108652432) (.L 89478472))))) (.N (.N (.N (.N (.L 87348032) (.L 85217592)) (.N (.L 98000232) (.L 95869792))) (.N (.N (.L 110782872) (.L 87348032)) (.N (.L 108652432) (.L 98000232)))) (.N (.N (.N (.L 98000232) (.L 95869792)) (.N (.L 100130672) (.L 98000232))) (.N (.N (.L 112913312) (.L 93739352)) (.N (.L 110782872) (.L 100130672)))))) (.N (.N (.N (.N (.N (.L 83087152) (.L 70304408)) (.N (.L 85217592) (.L 78826272))) (.N (.N (.L 106521992) (.L 78825985)) (.N (.L 104391552) (.L 89478472)))) (.N (.N (.N (.L 85217592) (.L 72434880)) (.N (.L 87348032) (.L 85217592))) (.N (.N (.L 108652432) (.L 89478472)) (.N (.L 106521992) (.L 91608912))))) (.N (.N (.N (.N (.L 102261112) (.L 87348032)) (.N (.L 104391552) (.L 93739352))) (.N (.N (.L 108652432) (.L 89478472)) (.N (.L 106521992) (.L 95869792)))) (.N (.N (.N (.L 100130672) (.L 93739352)) (.N (.L 102261112) (.L 95869792))) (.N (.N (.L 110782872) (.L 91608912)) (.N (.L 108652432) (.L 98000232))))))
def q12_s38 : BTree := .N (.N (.N (.N (.N (.N (.L 72434689) (.L 70304416)) (.N (.L 78826272) (.L 76695832))) (.N (.N (.L 74565392) (.L 68174056)) (.N (.L 80956712) (.L 83087152)))) (.N (.N (.N (.L 74565392) (.L 72434856)) (.N (.L 80956712) (.L 78826272))) (.N (.N (.L 76695832) (.L 74565376)) (.N (.L 83087152) (.L 85217592))))) (.N (.N (.N (.N (.L 74565392) (.L 72434936)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 76695832) (.L 72434944)) (.N (.L 108652432) (.L 106521992)))) (.N (.N (.N (.L 76695832) (.L 74565376)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 78826272) (.L 76695816)) (.N (.L 106521992) (.L 104391552)))))) (.N (.N (.N (.N (.N (.L 83087152) (.L 72434920)) (.N (.L 85217592) (.L 78826272))) (.N (.N (.L 85217592) (.L 83087152)) (.N (.L 87348032) (.L 85217592)))) (.N (.N (.N (.L 85217592) (.L 74565360)) (.N (.L 87348032) (.L 80956712))) (.N (.N (.L 87348032) (.L 85217592)) (.N (.L 89478472) (.L 87348032))))) (.N (.N (.N (.N (.L 98000232) (.L 74565376)) (.N (.L 108652432) (.L 106521992))) (.N (.N (.L 95869792) (.L 85217592)) (.N (.L 110782872) (.L 108652432)))) (.N (.N (.N (.L 95869792) (.L 76695816)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 93739352) (.L 87348032)) (.N (.L 108652432) (.L 106521992))))))
def q12_s39 : BTree := .N (.N (.N (.N (.N (.N (.L 83087152) (.L 80956712)) (.N (.L 93739352) (.L 91608912))) (.N (.N (.L 110782872) (.L 78826272)) (.N (.L 108652432) (.L 93739352)))) (.N (.N (.N (.L 85217592) (.L 83087152)) (.N (.L 91608912) (.L 89478472))) (.N (.N (.L 112913312) (.L 93739352)) (.N (.L 110782872) (.L 95869792))))) (.N (.N (.N (.N (.L 85217592) (.L 83087152)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 112913312) (.L 85217592)) (.N (.L 110782872) (.L 104391552)))) (.N (.N (.N (.L 100130672) (.L 98000232)) (.N (.L 102261112) (.L 100130672))) (.N (.N (.L 115043752) (.L 95869792)) (.N (.L 112913312) (.L 102261112)))))) (.N (.N (.N (.N (.N (.L 85217592) (.L 83087152)) (.N (.L 95869792) (.L 93739352))) (.N (.N (.L 108652432) (.L 85217592)) (.N (.L 106521992) (.L 95869792)))) (.N (.N (.N (.L 87348032) (.L 85217592)) (.N (.L 93739352) (.L 91608912))) (.N (.N (.L 110782872) (.L 91608912)) (.N (.L 108652432) (.L 93739352))))) (.N (.N (.N (.N (.L 100130672) (.L 85217592)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 110782872) (.L 87348032)) (.N (.L 108652432) (.L 106521992)))) (.N (.N (.N (.L 102261112) (.L 95869792)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 112913312) (.L 93739352)) (.N (.L 110782872) (.L 104391552))))))
def q12_s40 : BTree := .N (.N (.N (.N (.N (.N (.L 61782752) (.L 53260856)) (.N (.L 68174056) (.L 55391376))) (.N (.N (.L 76695832) (.L 51118082)) (.N (.L 87348032) (.L 89478472)))) (.N (.N (.N (.L 66043624) (.L 68173825)) (.N (.L 72434944) (.L 70304408))) (.N (.N (.L 78826272) (.L 72434952)) (.N (.L 89478472) (.L 91608912))))) (.N (.N (.N (.N (.L 63913192) (.L 61782752)) (.N (.L 95869792) (.L 93739352))) (.N (.N (.L 78826272) (.L 63913192)) (.N (.L 98000232) (.L 95869792)))) (.N (.N (.N (.L 68174064) (.L 70304488)) (.N (.L 98000232) (.L 95869792))) (.N (.N (.L 80956712) (.L 74565392)) (.N (.L 100130672) (.L 98000232)))))) (.N (.N (.N (.N (.N (.L 98000232) (.L 61782656)) (.N (.L 95869792) (.L 63913096))) (.N (.N (.L 100130672) (.L 80956712)) (.N (.L 98000232) (.L 91608912)))) (.N (.N (.N (.L 100130672) (.L 70304376)) (.N (.L 98000232) (.L 72434832))) (.N (.N (.L 102261112) (.L 83087152)) (.N (.L 100130672) (.L 93739352))))) (.N (.N (.N (.N (.L 100130672) (.L 63913192)) (.N (.L 102261112) (.L 91608912))) (.N (.N (.L 102261112) (.L 83087152)) (.N (.L 100130672) (.L 93739352)))) (.N (.N (.N (.L 102261112) (.L 72434928)) (.N (.L 104391552) (.L 93739352))) (.N (.N (.L 104391552) (.L 85217592)) (.N (.L 102261112) (.L 95869792))))))
def q12_s41 : BTree := .N (.N (.N (.N (.N (.N (.L 72434952) (.L 55391376)) (.N (.L 74565121) (.L 76695704))) (.N (.N (.L 104391552) (.L 72434952)) (.N (.L 102261112) (.L 91608912)))) (.N (.N (.N (.L 74565392) (.L 70304408)) (.N (.L 76695832) (.L 78826272))) (.N (.N (.L 106521992) (.L 87348032)) (.N (.L 104391552) (.L 93739352))))) (.N (.N (.N (.N (.L 74565392) (.L 72434952)) (.N (.L 93739352) (.L 91608912))) (.N (.N (.L 106521992) (.L 74565392)) (.N (.L 104391552) (.L 93739352)))) (.N (.N (.N (.L 93739352) (.L 91608912)) (.N (.L 95869792) (.L 93739352))) (.N (.N (.L 108652432) (.L 89478472)) (.N (.L 106521992) (.L 95869792)))))) (.N (.N (.N (.N (.N (.L 95869792) (.L 59652232)) (.N (.L 93739352) (.L 78825985))) (.N (.N (.L 102261112) (.L 83087152)) (.N (.L 100130672) (.L 93739352)))) (.N (.N (.N (.L 98000232) (.L 72434689)) (.N (.L 95869792) (.L 80956712))) (.N (.N (.L 104391552) (.L 85217592)) (.N (.L 102261112) (.L 95869792))))) (.N (.N (.N (.N (.L 102261112) (.L 70304512)) (.N (.L 104391552) (.L 89478472))) (.N (.N (.L 104391552) (.L 85217592)) (.N (.L 106521992) (.L 95869792)))) (.N (.N (.N (.L 100130672) (.L 89478472)) (.N (.L 102261112) (.L 91608912))) (.N (.N (.L 106521992) (.L 87348032)) (.N (.L 104391552) (.L 98000232))))))
def q12_s42 : BTree := .N (.N (.N (.N (.N (.N (.L 72434904) (.L 70304464)) (.N (.L 74565392) (.L 72434952))) (.N (.N (.L 78826272) (.L 68174040)) (.N (.L 85217592) (.L 87348032)))) (.N (.N (.N (.L 74565344) (.L 72434904)) (.N (.L 76695832) (.L 74565392))) (.N (.N (.L 80956712) (.L 74565392)) (.N (.L 87348032) (.L 89478472))))) (.N (.N (.N (.N (.L 74565121) (.L 72434904)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 80956712) (.L 70304480)) (.N (.L 108652432) (.L 106521992)))) (.N (.N (.N (.L 76695784) (.L 74565344)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 83087152) (.L 76695832)) (.N (.L 106521992) (.L 104391552)))))) (.N (.N (.N (.N (.N (.L 100130672) (.L 72434904)) (.N (.L 98000232) (.L 74565392))) (.N (.N (.L 102261112) (.L 83087152)) (.N (.L 100130672) (.L 89478472)))) (.N (.N (.N (.L 102261112) (.L 74565344)) (.N (.L 100130672) (.L 76695832))) (.N (.N (.L 104391552) (.L 85217592)) (.N (.L 102261112) (.L 91608912))))) (.N (.N (.N (.N (.L 102261112) (.L 74565360)) (.N (.L 108652432) (.L 106521992))) (.N (.N (.L 104391552) (.L 85217592)) (.N (.L 110782872) (.L 108652432)))) (.N (.N (.N (.L 104391552) (.L 76695800)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 106521992) (.L 87348032)) (.N (.L 108652432) (.L 106521992))))))
def q12_s43 : BTree := .N (.N (.N (.N (.N (.N (.L 74565392) (.L 72434952)) (.N (.L 93739352) (.L 91608912))) (.N (.N (.L 106521992) (.L 74565392)) (.N (.L 104391552) (.L 93739352)))) (.N (.N (.N (.L 76695832) (.L 74565376)) (.N (.L 91608912) (.L 89478472))) (.N (.N (.L 108652432) (.L 89478472)) (.N (.L 106521992) (.L 91608912))))) (.N (.N (.N (.N (.L 80956712) (.L 78826272)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 108652432) (.L 76695832)) (.N (.L 106521992) (.L 104391552)))) (.N (.N (.N (.L 95869792) (.L 93739352)) (.N (.L 102261112) (.L 100130672))) (.N (.N (.L 110782872) (.L 91608912)) (.N (.L 108652432) (.L 102261112)))))) (.N (.N (.N (.N (.N (.L 98000232) (.L 74565392)) (.N (.L 95869792) (.L 93739352))) (.N (.N (.L 104391552) (.L 85217592)) (.N (.L 102261112) (.L 95869792)))) (.N (.N (.N (.L 100130672) (.L 76695816)) (.N (.L 98000232) (.L 91608912))) (.N (.N (.L 106521992) (.L 87348032)) (.N (.L 104391552) (.L 93739352))))) (.N (.N (.N (.N (.L 100130672) (.L 80956712)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 106521992) (.L 87348032)) (.N (.L 108652432) (.L 106521992)))) (.N (.N (.N (.L 102261112) (.L 91608912)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 108652432) (.L 89478472)) (.N (.L 106521992) (.L 104391552))))))
def q12_s44 : BTree := .N (.N (.N (.N (.N (.N (.L 72434920) (.L 55391408)) (.N (.L 74565121) (.L 57521832))) (.N (.N (.L 74565392) (.L 63913192)) (.N (.L 85217592) (.L 87348032)))) (.N (.N (.N (.L 74565392) (.L 70304440)) (.N (.L 76695832) (.L 72434864))) (.N (.N (.L 76695832) (.L 72434944)) (.N (.L 87348032) (.L 89478472))))) (.N (.N (.N (.N (.L 74565392) (.L 70304488)) (.N (.L 98000232) (.L 95869792))) (.N (.N (.L 76695832) (.L 72434928)) (.N (.L 100130672) (.L 98000232)))) (.N (.N (.N (.L 76695832) (.L 72434928)) (.N (.L 100130672) (.L 98000232))) (.N (.N (.L 78826272) (.L 74565384)) (.N (.L 102261112) (.L 100130672)))))) (.N (.N (.N (.N (.N (.L 100130672) (.L 70304440)) (.N (.L 98000232) (.L 72434880))) (.N (.N (.L 102261112) (.L 78826272)) (.N (.L 100130672) (.L 89478472)))) (.N (.N (.N (.L 102261112) (.L 72434880)) (.N (.L 100130672) (.L 74565320))) (.N (.N (.L 104391552) (.L 80956712)) (.N (.L 102261112) (.L 91608912))))) (.N (.N (.N (.N (.L 102261112) (.L 72434928)) (.N (.L 104391552) (.L 93739352))) (.N (.N (.L 104391552) (.L 80956712)) (.N (.L 102261112) (.L 95869792)))) (.N (.N (.N (.L 104391552) (.L 74565368)) (.N (.L 106521992) (.L 95869792))) (.N (.N (.L 106521992) (.L 83087152)) (.N (.L 104391552) (.L 98000232))))))
def q12_s45 : BTree := .N (.N (.N (.N (.N (.N (.L 74565392) (.L 57521848)) (.N (.L 76695832) (.L 78826192))) (.N (.N (.L 106521992) (.L 70304512)) (.N (.L 104391552) (.L 89478472)))) (.N (.N (.N (.L 76695832) (.L 72434880)) (.N (.L 78826272) (.L 80956712))) (.N (.N (.L 108652432) (.L 89478472)) (.N (.L 106521992) (.L 91608912))))) (.N (.N (.N (.N (.L 76695832) (.L 72434944)) (.N (.L 95869792) (.L 93739352))) (.N (.N (.L 108652432) (.L 74565384)) (.N (.L 106521992) (.L 95869792)))) (.N (.N (.N (.L 95869792) (.L 93739352)) (.N (.L 98000232) (.L 95869792))) (.N (.N (.L 110782872) (.L 91608912)) (.N (.L 108652432) (.L 98000232)))))) (.N (.N (.N (.N (.N (.L 98000232) (.L 72434880)) (.N (.L 95869792) (.L 80956616))) (.N (.N (.L 104391552) (.L 80956712)) (.N (.L 102261112) (.L 91608912)))) (.N (.N (.N (.L 100130672) (.L 74565320)) (.N (.L 98000232) (.L 83087152))) (.N (.N (.L 106521992) (.L 87348032)) (.N (.L 104391552) (.L 93739352))))) (.N (.N (.N (.N (.L 104391552) (.L 74565368)) (.N (.L 106521992) (.L 91608577))) (.N (.N (.L 106521992) (.L 83087152)) (.N (.L 108652432) (.L 93739352)))) (.N (.N (.N (.L 102261112) (.L 91608912)) (.N (.L 104391552) (.L 93739352))) (.N (.N (.L 108652432) (.L 89478472)) (.N (.L 106521992) (.L 95869792))))))
def q12_s46 : BTree := .N (.N (.N (.N (.N (.N (.L 74565344) (.L 72434904)) (.N (.L 76695832) (.L 74565376))) (.N (.N (.L 76695553) (.L 70304480)) (.N (.L 83087152) (.L 85217592)))) (.N (.N (.N (.L 76695832) (.L 74565344)) (.N (.L 78826272) (.L 76695832))) (.N (.N (.L 78826272) (.L 76695816)) (.N (.L 85217592) (.L 87348032))))) (.N (.N (.N (.N (.L 76695832) (.L 74565360)) (.N (.L 108652432) (.L 106521992))) (.N (.N (.L 78826272) (.L 74565368)) (.N (.L 110782872) (.L 108652432)))) (.N (.N (.N (.L 78826272) (.L 76695800)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 80956712) (.L 78826256)) (.N (.L 108652432) (.L 106521992)))))) (.N (.N (.N (.N (.N (.L 102261112) (.L 74565344)) (.N (.L 100130672) (.L 76695800))) (.N (.N (.L 104391552) (.L 80956712)) (.N (.L 102261112) (.L 87348032)))) (.N (.N (.N (.L 104391552) (.L 76695784)) (.N (.L 102261112) (.L 78826272))) (.N (.N (.L 106521992) (.L 83087152)) (.N (.L 104391552) (.L 89478472))))) (.N (.N (.N (.N (.L 104391552) (.L 76695800)) (.N (.L 110782872) (.L 108652432))) (.N (.N (.L 106521992) (.L 83087152)) (.N (.L 112913312) (.L 110782872)))) (.N (.N (.N (.L 106521992) (.L 78826240)) (.N (.L 108652432) (.L 106521992))) (.N (.N (.L 108652432) (.L 85217592)) (.N (.L 110782872) (.L 108652432))))))
def q12_s47 : BTree := .N (.N (.N (.N (.N (.N (.L 80956712) (.L 78826272)) (.N (.L 95869792) (.L 93739352))) (.N (.N (.L 108652432) (.L 76695832)) (.N (.L 106521992) (.L 95869792)))) (.N (.N (.N (.L 83087152) (.L 80956712)) (.N (.L 93739352) (.L 91608912))) (.N (.N (.L 110782872) (.L 91608912)) (.N (.L 108652432) (.L 93739352))))) (.N (.N (.N (.N (.L 83087152) (.L 80956712)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 110782872) (.L 78826272)) (.N (.L 108652432) (.L 106521992)))) (.N (.N (.N (.L 98000232) (.L 95869792)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 112913312) (.L 93739352)) (.N (.L 110782872) (.L 104391552)))))) (.N (.N (.N (.N (.N (.L 100130672) (.L 80956712)) (.N (.L 98000232) (.L 95869792))) (.N (.N (.L 106521992) (.L 83087152)) (.N (.L 104391552) (.L 98000232)))) (.N (.N (.N (.L 102261112) (.L 83087152)) (.N (.L 100130672) (.L 93739352))) (.N (.N (.L 108652432) (.L 89478472)) (.N (.L 106521992) (.L 95869792))))) (.N (.N (.N (.N (.L 102261112) (.L 83087152)) (.N (.L 108652432) (.L 106521992))) (.N (.N (.L 108652432) (.L 85217592)) (.N (.L 110782872) (.L 108652432)))) (.N (.N (.N (.L 104391552) (.L 93739352)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 110782872) (.L 91608912)) (.N (.L 108652432) (.L 106521992))))))
def q12_s48 : BTree := .N (.N (.N (.N (.N (.N (.L 31956592) (.L 17039362)) (.N (.L 36216952) (.L 29824528))) (.N (.N (.L 72434952) (.L 31956592)) (.N (.L 74565392) (.L 36216952)))) (.N (.N (.N (.L 61782136) (.L 57521728)) (.N (.L 70304512) (.L 66043464))) (.N (.N (.L 74565392) (.L 59652232)) (.N (.L 76695832) (.L 68173968))))) (.N (.N (.N (.N (.L 12782120) (.L 14911520)) (.N (.L 78826272) (.L 31948802))) (.N (.N (.L 74565392) (.L 23429640)) (.N (.L 80956712) (.L 78826272)))) (.N (.N (.N (.L 63913168) (.L 23431720)) (.N (.L 98000232) (.L 95869792))) (.N (.N (.L 76695832) (.L 25559042)) (.N (.L 95869792) (.L 93739352)))))) (.N (.N (.N (.N (.N (.L 68173960) (.L 51130448)) (.N (.L 78826272) (.L 53260888))) (.N (.N (.L 74565392) (.L 72434952)) (.N (.L 80956712) (.L 74565392)))) (.N (.N (.N (.L 70304416) (.L 55390792)) (.N (.L 80956712) (.L 68173920))) (.N (.N (.L 76695832) (.L 74565392)) (.N (.L 83087152) (.L 76695832))))) (.N (.N (.N (.N (.L 95869792) (.L 19139112)) (.N (.L 98000232) (.L 91608912))) (.N (.N (.L 93739352) (.L 20971523)) (.N (.L 95869792) (.L 89478472)))) (.N (.N (.N (.L 93739352) (.L 20971523)) (.N (.L 100130672) (.L 93739352))) (.N (.N (.L 91608912) (.L 76695832)) (.N (.L 98000232) (.L 91608912))))))
def q12_s49 : BTree := .N (.N (.N (.N (.N (.N (.L 44738680) (.L 40478272)) (.N (.L 46858242) (.L 72434952))) (.N (.N (.L 104391552) (.L 53260920)) (.N (.L 102261112) (.L 74565392)))) (.N (.N (.N (.L 74565392) (.L 66043464)) (.N (.L 76695832) (.L 78826272))) (.N (.N (.L 106521992) (.L 87348032)) (.N (.L 104391552) (.L 85217592))))) (.N (.N (.N (.N (.L 83087152) (.L 80956712)) (.N (.L 85217592) (.L 83087152))) (.N (.N (.L 106521992) (.L 83087152)) (.N (.L 104391552) (.L 85217592)))) (.N (.N (.N (.L 93739352) (.L 91608912)) (.N (.L 95869792) (.L 93739352))) (.N (.N (.L 108652432) (.L 89478472)) (.N (.L 106521992) (.L 91608912)))))) (.N (.N (.N (.N (.N (.L 70304400) (.L 55390808)) (.N (.L 80956712) (.L 74565392))) (.N (.N (.L 102261112) (.L 74565392)) (.N (.L 100130672) (.L 76695832)))) (.N (.N (.N (.L 76695832) (.L 68173952)) (.N (.L 83087152) (.L 80956712))) (.N (.N (.L 104391552) (.L 85217592)) (.N (.L 102261112) (.L 83087152))))) (.N (.N (.N (.N (.L 98000232) (.L 83087152)) (.N (.L 100130672) (.L 89478472))) (.N (.N (.L 104391552) (.L 85217592)) (.N (.L 102261112) (.L 87348032)))) (.N (.N (.N (.L 95869792) (.L 89478472)) (.N (.L 98000232) (.L 91608912))) (.N (.N (.L 106521992) (.L 87348032)) (.N (.L 104391552) (.L 89478472))))))
def q12_s50 : BTree := .N (.N (.N (.N (.N (.N (.L 63905896) (.L 61781088)) (.N (.L 66027522) (.L 72434952))) (.N (.N (.L 78826272) (.L 63911528)) (.N (.L 80956712) (.L 74565392)))) (.N (.N (.N (.L 66027522) (.L 68173928)) (.N (.L 72434952) (.L 74565392))) (.N (.N (.L 80956712) (.L 70304400)) (.N (.L 83087152) (.L 76695832))))) (.N (.N (.N (.N (.L 70304448) (.L 68174008)) (.N (.L 102261112) (.L 100130672))) (.N (.N (.L 80956712) (.L 66027522)) (.N (.L 104391552) (.L 102261112)))) (.N (.N (.N (.L 72434888) (.L 70304432)) (.N (.L 100130672) (.L 98000232))) (.N (.N (.L 83087152) (.L 72434840)) (.N (.L 102261112) (.L 100130672)))))) (.N (.N (.N (.N (.N (.L 66027522) (.L 63910488)) (.N (.L 80956712) (.L 74565392))) (.N (.N (.L 85217592) (.L 83087152)) (.N (.L 83087152) (.L 80956712)))) (.N (.N (.N (.L 72434840) (.L 70304400)) (.N (.L 83087152) (.L 76695832))) (.N (.N (.L 87348032) (.L 85217592)) (.N (.L 85217592) (.L 83087152))))) (.N (.N (.N (.N (.L 93739352) (.L 70304448)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 91608912) (.L 85217592)) (.N (.L 106521992) (.L 104391552)))) (.N (.N (.N (.L 91608912) (.L 72434872)) (.N (.L 102261112) (.L 100130672))) (.N (.N (.L 89478472) (.L 87348032)) (.N (.L 104391552) (.L 102261112))))))
def q12_s51 : BTree := .N (.N (.N (.N (.N (.N (.L 74565392) (.L 68173928)) (.N (.L 89478472) (.L 87348032))) (.N (.N (.L 106521992) (.L 70304257)) (.N (.L 104391552) (.L 89478472)))) (.N (.N (.N (.L 76695832) (.L 70304496)) (.N (.L 87348032) (.L 85217592))) (.N (.N (.L 108652432) (.L 89478472)) (.N (.L 106521992) (.L 91608912))))) (.N (.N (.N (.N (.L 80956712) (.L 78826272)) (.N (.L 100130672) (.L 98000232))) (.N (.N (.L 108652432) (.L 80956712)) (.N (.L 106521992) (.L 100130672)))) (.N (.N (.N (.L 95869792) (.L 93739352)) (.N (.L 98000232) (.L 95869792))) (.N (.N (.L 110782872) (.L 91608912)) (.N (.L 108652432) (.L 98000232)))))) (.N (.N (.N (.N (.N (.L 76695832) (.L 66027522)) (.N (.L 91608912) (.L 89478472))) (.N (.N (.L 104391552) (.L 85217592)) (.N (.L 102261112) (.L 91608912)))) (.N (.N (.N (.L 78826272) (.L 72434936)) (.N (.L 89478472) (.L 87348032))) (.N (.N (.L 106521992) (.L 87348032)) (.N (.L 104391552) (.L 89478472))))) (.N (.N (.N (.N (.L 95869792) (.L 80956712)) (.N (.L 102261112) (.L 100130672))) (.N (.N (.L 106521992) (.L 87348032)) (.N (.L 104391552) (.L 102261112)))) (.N (.N (.N (.L 98000232) (.L 91608912)) (.N (.L 100130672) (.L 98000232))) (.N (.N (.L 108652432) (.L 89478472)) (.N (.L 106521992) (.L 100130672))))))
def q12_s52 : BTree := .N (.N (.N (.N (.N (.N (.L 68174072) (.L 34086992)) (.N (.L 70304512) (.L 31954968))) (.N (.N (.L 74565376) (.L 40478344)) (.N (.L 76695816) (.L 38338562)))) (.N (.N (.N (.L 70304512) (.L 61782104)) (.N (.L 72434952) (.L 68173936))) (.N (.N (.L 76695553) (.L 63913088)) (.N (.L 78826256) (.L 70304376))))) (.N (.N (.N (.N (.L 70304512) (.L 66043544)) (.N (.L 98000232) (.L 95869792))) (.N (.N (.L 76695553) (.L 68173968)) (.N (.L 100130672) (.L 98000232)))) (.N (.N (.N (.L 72434952) (.L 63897602)) (.N (.L 100130672) (.L 98000232))) (.N (.N (.L 78826256) (.L 66043528)) (.N (.L 102261112) (.L 100130672)))))) (.N (.N (.N (.N (.N (.L 78826272) (.L 66043528)) (.N (.L 80956712) (.L 68173952))) (.N (.N (.L 80956712) (.L 74565376)) (.N (.L 83087152) (.L 76695816)))) (.N (.N (.N (.L 80956712) (.L 63897602)) (.N (.L 83087152) (.L 70304376))) (.N (.N (.L 83087152) (.L 76695688)) (.N (.L 85217592) (.L 78825985))))) (.N (.N (.N (.N (.L 98000232) (.L 68174016)) (.N (.L 100130672) (.L 93739352))) (.N (.N (.L 95869792) (.L 72434952)) (.N (.L 98000232) (.L 95869792)))) (.N (.N (.N (.L 95869792) (.L 66043592)) (.N (.L 102261112) (.L 95869792))) (.N (.N (.L 93739352) (.L 74565392)) (.N (.L 100130672) (.L 98000232))))))
def q12_s53 : BTree := .N (.N (.N (.N (.N (.N (.L 46858242) (.L 38347336)) (.N (.L 76695832) (.L 74565392))) (.N (.N (.L 106521992) (.L 57521872)) (.N (.L 104391552) (.L 76695832)))) (.N (.N (.N (.L 76695832) (.L 68174000)) (.N (.L 78826272) (.L 80956712))) (.N (.N (.L 108652432) (.L 89478472)) (.N (.L 106521992) (.L 87348032))))) (.N (.N (.N (.N (.L 85217592) (.L 83087152)) (.N (.L 95869792) (.L 93739352))) (.N (.N (.L 108652432) (.L 85217592)) (.N (.L 106521992) (.L 95869792)))) (.N (.N (.N (.L 95869792) (.L 93739352)) (.N (.L 98000232) (.L 95869792))) (.N (.N (.L 110782872) (.L 91608912)) (.N (.L 108652432) (.L 98000232)))))) (.N (.N (.N (.N (.N (.L 80956712) (.L 68173984)) (.N (.L 83087152) (.L 76695832))) (.N (.N (.L 104391552) (.L 76695816)) (.N (.L 102261112) (.L 78826272)))) (.N (.N (.N (.L 83087152) (.L 70304440)) (.N (.L 85217592) (.L 83087152))) (.N (.N (.L 106521992) (.L 87348032)) (.N (.L 104391552) (.L 85217592))))) (.N (.N (.N (.N (.L 100130672) (.L 85217592)) (.N (.L 102261112) (.L 91608912))) (.N (.N (.L 106521992) (.L 87348032)) (.N (.L 104391552) (.L 93739352)))) (.N (.N (.N (.L 98000232) (.L 91608912)) (.N (.L 100130672) (.L 93739352))) (.N (.N (.L 108652432) (.L 89478472)) (.N (.L 106521992) (.L 95869792))))))
def q12_s54 : BTree := .N (.N (.N (.N (.N (.N (.L 70304512) (.L 63913080)) (.N (.L 76695832) (.L 74565392))) (.N (.N (.L 76695832) (.L 66043536)) (.N (.L 78826272) (.L 76695832)))) (.N (.N (.N (.L 72434952) (.L 70304368)) (.N (.L 78826272) (.L 76695832))) (.N (.N (.L 78826272) (.L 72434689)) (.N (.L 80956712) (.L 78826272))))) (.N (.N (.N (.N (.L 72434952) (.L 70304448)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 78826272) (.L 70304440)) (.N (.L 106521992) (.L 104391552)))) (.N (.N (.N (.L 74565392) (.L 72434888)) (.N (.L 102261112) (.L 100130672))) (.N (.N (.L 80956712) (.L 74565312)) (.N (.L 104391552) (.L 102261112)))))) (.N (.N (.N (.N (.N (.L 80956712) (.L 68174064)) (.N (.L 83087152) (.L 76695832))) (.N (.N (.L 83087152) (.L 80956712)) (.N (.L 85217592) (.L 78826272)))) (.N (.N (.N (.L 83087152) (.L 72434936)) (.N (.L 85217592) (.L 78826272))) (.N (.N (.L 85217592) (.L 83087152)) (.N (.L 87348032) (.L 80956712))))) (.N (.N (.N (.N (.L 95869792) (.L 72434936)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 93739352) (.L 83087152)) (.N (.L 108652432) (.L 106521992)))) (.N (.N (.N (.L 93739352) (.L 74565376)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 91608912) (.L 85217592)) (.N (.L 106521992) (.L 104391552))))))
def q12_s55 : BTree := .N (.N (.N (.N (.N (.N (.L 80956712) (.L 78826272)) (.N (.L 91608912) (.L 89478472))) (.N (.N (.L 108652432) (.L 76695832)) (.N (.L 106521992) (.L 91608912)))) (.N (.N (.N (.L 83087152) (.L 80956712)) (.N (.L 89478472) (.L 87348032))) (.N (.N (.L 110782872) (.L 91608912)) (.N (.L 108652432) (.L 93739352))))) (.N (.N (.N (.N (.L 83087152) (.L 80956712)) (.N (.L 102261112) (.L 100130672))) (.N (.N (.L 110782872) (.L 83087152)) (.N (.L 108652432) (.L 102261112)))) (.N (.N (.N (.L 98000232) (.L 95869792)) (.N (.L 100130672) (.L 98000232))) (.N (.N (.L 112913312) (.L 93739352)) (.N (.L 110782872) (.L 100130672)))))) (.N (.N (.N (.N (.N (.L 83087152) (.L 80956712)) (.N (.L 93739352) (.L 91608912))) (.N (.N (.L 106521992) (.L 83087152)) (.N (.L 104391552) (.L 93739352)))) (.N (.N (.N (.L 85217592) (.L 83087152)) (.N (.L 91608912) (.L 89478472))) (.N (.N (.L 108652432) (.L 89478472)) (.N (.L 106521992) (.L 91608912))))) (.N (.N (.N (.N (.L 98000232) (.L 83087152)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 108652432) (.L 85217592)) (.N (.L 106521992) (.L 104391552)))) (.N (.N (.N (.L 100130672) (.L 93739352)) (.N (.L 102261112) (.L 100130672))) (.N (.N (.L 110782872) (.L 91608912)) (.N (.L 108652432) (.L 102261112))))))
def q12_s56 : BTree := .N (.N (.N (.N (.N (.N (.L 55391432) (.L 46869040)) (.N (.L 66043632) (.L 48999448))) (.N (.N (.L 78826272) (.L 48999544)) (.N (.L 80956712) (.L 51130528)))) (.N (.N (.N (.L 63913168) (.L 59652152)) (.N (.L 70304504) (.L 68173825))) (.N (.N (.L 80956712) (.L 61782672)) (.N (.L 83087152) (.L 70304408))))) (.N (.N (.N (.N (.L 25559042) (.L 23431720)) (.N (.L 76695832) (.L 74565392))) (.N (.N (.L 80956712) (.L 51130528)) (.N (.L 83087152) (.L 76695832)))) (.N (.N (.N (.L 66043608) (.L 61782688)) (.N (.L 95869792) (.L 93739352))) (.N (.N (.L 83087152) (.L 63913112)) (.N (.L 93739352) (.L 91608912)))))) (.N (.N (.N (.N (.N (.L 95869792) (.L 48999480)) (.N (.L 93739352) (.L 51118082))) (.N (.N (.L 98000232) (.L 78826272)) (.N (.L 95869792) (.L 76695832)))) (.N (.N (.N (.L 98000232) (.L 57507842)) (.N (.L 95869792) (.L 70304360))) (.N (.N (.L 100130672) (.L 80956712)) (.N (.L 98000232) (.L 78826272))))) (.N (.N (.N (.N (.L 98000232) (.L 20971523)) (.N (.L 100130672) (.L 89478472))) (.N (.N (.L 100130672) (.L 80956712)) (.N (.L 98000232) (.L 87348032)))) (.N (.N (.N (.L 100130672) (.L 59652264)) (.N (.L 102261112) (.L 91608912))) (.N (.N (.L 102261112) (.L 83087152)) (.N (.L 100130672) (.L 89478472))))))
def q12_s57 : BTree := .N (.N (.N (.N (.N (.N (.L 70304512) (.L 48998456)) (.N (.L 72434936) (.L 74565376))) (.N (.N (.L 102261112) (.L 51118082)) (.N (.L 100130672) (.L 76695816)))) (.N (.N (.N (.L 72434952) (.L 68173984)) (.N (.L 74565392) (.L 76695832))) (.N (.N (.L 104391552) (.L 85217592)) (.N (.L 102261112) (.L 83087152))))) (.N (.N (.N (.N (.L 72434952) (.L 51118082)) (.N (.L 78825985) (.L 76695816))) (.N (.N (.L 104391552) (.L 53260968)) (.N (.L 102261112) (.L 78825985)))) (.N (.N (.N (.L 91608912) (.L 89478472)) (.N (.L 93739352) (.L 91608912))) (.N (.N (.L 106521992) (.L 87348032)) (.N (.L 104391552) (.L 89478472)))))) (.N (.N (.N (.N (.N (.L 93739352) (.L 57521808)) (.N (.L 91608912) (.L 76695816))) (.N (.N (.L 100130672) (.L 80956712)) (.N (.L 98000232) (.L 78826272)))) (.N (.N (.N (.L 95869792) (.L 70304408)) (.N (.L 93739352) (.L 78826272))) (.N (.N (.L 102261112) (.L 83087152)) (.N (.L 100130672) (.L 80956712))))) (.N (.N (.N (.N (.L 100130672) (.L 59652248)) (.N (.L 102261112) (.L 87348032))) (.N (.N (.L 102261112) (.L 83087152)) (.N (.L 104391552) (.L 85217592)))) (.N (.N (.N (.L 98000232) (.L 87348032)) (.N (.L 100130672) (.L 89478472))) (.N (.N (.L 104391552) (.L 85217592)) (.N (.L 102261112) (.L 87347713))))))
def q12_s58 : BTree := .N (.N (.N (.N (.N (.N (.L 66043584) (.L 63897602)) (.N (.L 68174072) (.L 70304512))) (.N (.N (.L 80956712) (.L 66043552)) (.N (.L 83087152) (.L 72434952)))) (.N (.N (.N (.L 68173832) (.L 70304320)) (.N (.L 72434689) (.L 72434952))) (.N (.N (.L 83087152) (.L 72434840)) (.N (.L 85217592) (.L 74565392))))) (.N (.N (.N (.N (.L 72434872) (.L 70304432)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 83087152) (.L 68173992)) (.N (.L 106521992) (.L 104391552)))) (.N (.N (.N (.L 74565121) (.L 72434856)) (.N (.L 102261112) (.L 100130672))) (.N (.N (.L 85217592) (.L 74565121)) (.N (.L 104391552) (.L 102261112)))))) (.N (.N (.N (.N (.N (.L 98000232) (.L 66043616)) (.N (.L 95869792) (.L 72434952))) (.N (.N (.L 100130672) (.L 80956712)) (.N (.L 98000232) (.L 78826272)))) (.N (.N (.N (.L 100130672) (.L 72434920)) (.N (.L 98000232) (.L 74565392))) (.N (.N (.L 102261112) (.L 83087152)) (.N (.L 100130672) (.L 80956712))))) (.N (.N (.N (.N (.L 100130672) (.L 72434920)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 102261112) (.L 83087152)) (.N (.L 108652432) (.L 106521992)))) (.N (.N (.N (.L 102261112) (.L 74565360)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 104391552) (.L 85217592)) (.N (.L 106521992) (.L 104391552))))))
def q12_s59 : BTree := .N (.N (.N (.N (.N (.N (.L 72434952) (.L 70304512)) (.N (.L 91608912) (.L 89478472))) (.N (.N (.L 104391552) (.L 72434952)) (.N (.L 102261112) (.L 91608912)))) (.N (.N (.N (.L 74565121) (.L 72434936)) (.N (.L 89478472) (.L 87348032))) (.N (.N (.L 106521992) (.L 87348032)) (.N (.L 104391552) (.L 89478472))))) (.N (.N (.N (.N (.L 78826272) (.L 76695832)) (.N (.L 102261112) (.L 100130672))) (.N (.N (.L 106521992) (.L 74565392)) (.N (.L 104391552) (.L 102261112)))) (.N (.N (.N (.L 93739352) (.L 91608912)) (.N (.L 100130672) (.L 98000232))) (.N (.N (.L 108652432) (.L 89478472)) (.N (.L 106521992) (.L 100130672)))))) (.N (.N (.N (.N (.N (.L 95869792) (.L 72434952)) (.N (.L 93739352) (.L 91608912))) (.N (.N (.L 102261112) (.L 83087152)) (.N (.L 100130672) (.L 93739352)))) (.N (.N (.N (.L 98000232) (.L 74565376)) (.N (.L 95869792) (.L 89478472))) (.N (.N (.L 104391552) (.L 85217592)) (.N (.L 102261112) (.L 91608912))))) (.N (.N (.N (.N (.L 98000232) (.L 78826272)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 104391552) (.L 85217592)) (.N (.L 106521992) (.L 104391552)))) (.N (.N (.N (.L 100130672) (.L 89478472)) (.N (.L 102261112) (.L 100130672))) (.N (.N (.L 106521992) (.L 87348032)) (.N (.L 104391552) (.L 102261112))))))
def q12_s60 : BTree := .N (.N (.N (.N (.N (.N (.L 70304512) (.L 53260888)) (.N (.L 72434952) (.L 51118082))) (.N (.N (.L 76695832) (.L 55391376)) (.N (.L 78826272) (.L 53260952)))) (.N (.N (.N (.L 72434952) (.L 63913056)) (.N (.L 74565392) (.L 70304360))) (.N (.N (.L 78826272) (.L 66043528)) (.N (.L 80956712) (.L 72434689))))) (.N (.N (.N (.N (.L 72434952) (.L 68174000)) (.N (.L 95869792) (.L 93739352))) (.N (.N (.L 78826272) (.L 70304424)) (.N (.L 98000232) (.L 95869792)))) (.N (.N (.N (.L 74565392) (.L 66043560)) (.N (.L 98000232) (.L 95869792))) (.N (.N (.L 80956712) (.L 68173825)) (.N (.L 100130672) (.L 98000232)))))) (.N (.N (.N (.N (.N (.L 98000232) (.L 68174000)) (.N (.L 95869792) (.L 70304440))) (.N (.N (.L 100130672) (.L 76695832)) (.N (.L 98000232) (.L 78826256)))) (.N (.N (.N (.L 100130672) (.L 66043576)) (.N (.L 98000232) (.L 72434880))) (.N (.N (.L 102261112) (.L 78826272)) (.N (.L 100130672) (.L 80956696))))) (.N (.N (.N (.N (.L 100130672) (.L 70304440)) (.N (.L 102261112) (.L 91608912))) (.N (.N (.L 102261112) (.L 78826272)) (.N (.L 100130672) (.L 93739352)))) (.N (.N (.N (.L 102261112) (.L 68174016)) (.N (.L 104391552) (.L 93739352))) (.N (.N (.L 104391552) (.L 80956712)) (.N (.L 102261112) (.L 95869792))))))
def q12_s61 : BTree := .N (.N (.N (.N (.N (.N (.L 72434952) (.L 55391328)) (.N (.L 74565392) (.L 76695816))) (.N (.N (.L 104391552) (.L 57521864)) (.N (.L 102261112) (.L 78826256)))) (.N (.N (.N (.L 74565392) (.L 70304424)) (.N (.L 76695832) (.L 78826272))) (.N (.N (.L 106521992) (.L 87348032)) (.N (.L 104391552) (.L 85217592))))) (.N (.N (.N (.N (.L 74565392) (.L 70304440)) (.N (.L 93739352) (.L 91608912))) (.N (.N (.L 106521992) (.L 72434880)) (.N (.L 104391552) (.L 93739352)))) (.N (.N (.N (.L 93739352) (.L 91608912)) (.N (.L 95869792) (.L 93739352))) (.N (.N (.L 108652432) (.L 89478472)) (.N (.L 106521992) (.L 95869792)))))) (.N (.N (.N (.N (.N (.L 95869792) (.L 70304424)) (.N (.L 93739352) (.L 78826256))) (.N (.N (.L 102261112) (.L 78826272)) (.N (.L 100130672) (.L 80956712)))) (.N (.N (.N (.L 98000232) (.L 72434880)) (.N (.L 95869792) (.L 80956712))) (.N (.N (.L 104391552) (.L 85217592)) (.N (.L 102261112) (.L 83087152))))) (.N (.N (.N (.N (.L 102261112) (.L 72434689)) (.N (.L 104391552) (.L 89478472))) (.N (.N (.L 104391552) (.L 80956712)) (.N (.L 106521992) (.L 91608912)))) (.N (.N (.N (.L 100130672) (.L 89478472)) (.N (.L 102261112) (.L 91608912))) (.N (.N (.L 106521992) (.L 87348032)) (.N (.L 104391552) (.L 93739352))))))
def q12_s62 : BTree := .N (.N (.N (.N (.N (.N (.L 72434952) (.L 66043520)) (.N (.L 74565392) (.L 72434936))) (.N (.N (.L 78826272) (.L 68173992)) (.N (.L 80956712) (.L 74565376)))) (.N (.N (.N (.L 74565392) (.L 72434689)) (.N (.L 76695832) (.L 74565392))) (.N (.N (.L 80956712) (.L 74565280)) (.N (.L 83087152) (.L 76695832))))) (.N (.N (.N (.N (.L 74565392) (.L 72434872)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 80956712) (.L 72434864)) (.N (.L 108652432) (.L 106521992)))) (.N (.N (.N (.L 76695832) (.L 74565312)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 83087152) (.L 76695736)) (.N (.L 106521992) (.L 104391552)))))) (.N (.N (.N (.N (.N (.L 100130672) (.L 70304488)) (.N (.L 98000232) (.L 74565360))) (.N (.N (.L 102261112) (.L 78826272)) (.N (.L 100130672) (.L 80956417)))) (.N (.N (.N (.L 102261112) (.L 74565360)) (.N (.L 100130672) (.L 76695832))) (.N (.N (.L 104391552) (.L 80956712)) (.N (.L 102261112) (.L 83087136))))) (.N (.N (.N (.N (.L 102261112) (.L 74565360)) (.N (.L 108652432) (.L 106521992))) (.N (.N (.L 104391552) (.L 80956712)) (.N (.L 110782872) (.L 108652432)))) (.N (.N (.N (.L 104391552) (.L 76695800)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 106521992) (.L 83087152)) (.N (.L 108652432) (.L 106521992))))))
def q12_s63 : BTree := .N (.N (.N (.N (.N (.N (.L 78826272) (.L 76695832)) (.N (.L 93739352) (.L 91608912))) (.N (.N (.L 106521992) (.L 74565392)) (.N (.L 104391552) (.L 93739352)))) (.N (.N (.N (.L 80956712) (.L 78826272)) (.N (.L 91608912) (.L 89478472))) (.N (.N (.L 108652432) (.L 89478472)) (.N (.L 106521992) (.L 91608912))))) (.N (.N (.N (.N (.L 80956712) (.L 78826272)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 108652432) (.L 76695553)) (.N (.L 106521992) (.L 104391552)))) (.N (.N (.N (.L 95869792) (.L 93739352)) (.N (.L 102261112) (.L 100130672))) (.N (.N (.L 110782872) (.L 91608912)) (.N (.L 108652432) (.L 102261112)))))) (.N (.N (.N (.N (.N (.L 98000232) (.L 78826272)) (.N (.L 95869792) (.L 93739352))) (.N (.N (.L 104391552) (.L 80956712)) (.N (.L 102261112) (.L 95869792)))) (.N (.N (.N (.L 100130672) (.L 80956712)) (.N (.L 98000232) (.L 91608912))) (.N (.N (.L 106521992) (.L 87348032)) (.N (.L 104391552) (.L 93739352))))) (.N (.N (.N (.N (.L 100130672) (.L 80956712)) (.N (.L 106521992) (.L 104391552))) (.N (.N (.L 106521992) (.L 83087152)) (.N (.L 108652432) (.L 106521992)))) (.N (.N (.N (.L 102261112) (.L 91608912)) (.N (.L 104391552) (.L 102261112))) (.N (.N (.L 108652432) (.L 89478472)) (.N (.L 106521992) (.L 104391552))))))
lemma h12_0 : checkCube ok4 q12_s0 [q12_s1, q12_s2, q12_s4, q12_s8, q12_s16, q12_s32] = true := rfl
lemma h12_1 : checkCube ok4 q12_s1 [q12_s0, q12_s3, q12_s5, q12_s9, q12_s17, q12_s33] = true := rfl
lemma h12_2 : checkCube ok4 q12_s2 [q12_s3, q12_s0, q12_s6, q12_s10, q12_s18, q12_s34] = true := rfl
lemma h12_3 : checkCube ok4 q12_s3 [q12_s2, q12_s1, q12_s7, q12_s11, q12_s19, q12_s35] = true := rfl
lemma h12_4 : checkCube ok4 q12_s4 [q12_s5, q12_s6, q12_s0, q12_s12, q12_s20, q12_s36] = true := rfl
lemma h12_5 : checkCube ok4 q12_s5 [q12_s4, q12_s7, q12_s1, q12_s13, q12_s21, q12_s37] = true := rfl
lemma h12_6 : checkCube ok4 q12_s6 [q12_s7, q12_s4, q12_s2, q12_s14, q12_s22, q12_s38] = true := rfl
lemma h12_7 : checkCube ok4 q12_s7 [q12_s6, q12_s5, q12_s3, q12_s15, q12_s23, q12_s39] = true := rfl
lemma h12_8 : checkCube ok4 q12_s8 [q12_s9, q12_s10, q12_s12, q12_s0, q12_s24, q12_s40] = true := rfl
lemma h12_9 : checkCube ok4 q12_s9 [q12_s8, q12_s11, q12_s13, q12_s1, q12_s25, q12_s41] = true := rfl
lemma h12_10 : checkCube ok4 q12_s10 [q12_s11, q12_s8, q12_s14, q12_s2, q12_s26, q12_s42] = true := rfl
lemma h12_11 : checkCube ok4 q12_s11 [q12_s10, q12_s9, q12_s15, q12_s3, q12_s27, q12_s43] = true := rfl
lemma h12_12 : checkCube ok4 q12_s12 [q12_s13, q12_s14, q12_s8, q12_s4, q12_s28, q12_s44] = true := rfl
lemma h12_13 : checkCube ok4 q12_s13 [q12_s12, q12_s15, q12_s9, q12_s5, q12_s29, q12_s45] = true := rfl
lemma h12_14 : checkCube ok4 q12_s14 [q12_s15, q12_s12, q12_s10, q12_s6, q12_s30, q12_s46] = true := rfl
lemma h12_15 : checkCube ok4 q12_s15 [q12_s14, q12_s13, q12_s11, q12_s7, q12_s31, q12_s47] = true := rfl
lemma h12_16 : checkCube ok4 q12_s16 [q12_s17, q12_s18, q12_s20, q12_s24, q12_s0, q12_s48] = true := rfl
lemma h12_17 : checkCube ok4 q12_s17 [q12_s16, q12_s19, q12_s21, q12_s25, q12_s1, q12_s49] = true := rfl
lemma h12_18 : checkCube ok4 q12_s18 [q12_s19, q12_s16, q12_s22, q12_s26, q12_s2, q12_s50] = true := rfl
lemma h12_19 : checkCube ok4 q12_s19 [q12_s18, q12_s17, q12_s23, q12_s27, q12_s3, q12_s51] = true := rfl
lemma h12_20 : checkCube ok4 q12_s20 [q12_s21, q12_s22, q12_s16, q12_s28, q12_s4, q12_s52] = true := rfl
lemma h12_21 : checkCube ok4 q12_s21 [q12_s20, q12_s23, q12_s17, q12_s29, q12_s5, q12_s53] = true := rfl
lemma h12_22 : checkCube ok4 q12_s22 [q12_s23, q12_s20, q12_s18, q12_s30, q12_s6, q12_s54] = true := rfl
lemma h12_23 : checkCube ok4 q12_s23 [q12_s22, q12_s21, q12_s19, q12_s31, q12_s7, q12_s55] = true := rfl
lemma h12_24 : checkCube ok4 q12_s24 [q12_s25, q12_s26, q12_s28, q12_s16, q12_s8, q12_s56] = true := rfl
lemma h12_25 : checkCube ok4 q12_s25 [q12_s24, q12_s27, q12_s29, q12_s17, q12_s9, q12_s57] = true := rfl
lemma h12_26 : checkCube ok4 q12_s26 [q12_s27, q12_s24, q12_s30, q12_s18, q12_s10, q12_s58] = true := rfl
lemma h12_27 : checkCube ok4 q12_s27 [q12_s26, q12_s25, q12_s31, q12_s19, q12_s11, q12_s59] = true := rfl
lemma h12_28 : checkCube ok4 q12_s28 [q12_s29, q12_s30, q12_s24, q12_s20, q12_s12, q12_s60] = true := rfl
lemma h12_29 : checkCube ok4 q12_s29 [q12_s28, q12_s31, q12_s25, q12_s21, q12_s13, q12_s61] = true := rfl
lemma h12_30 : checkCube ok4 q12_s30 [q12_s31, q12_s28, q12_s26, q12_s22, q12_s14, q12_s62] = true := rfl
lemma h12_31 : checkCube ok4 q12_s31 [q12_s30, q12_s29, q12_s27, q12_s23, q12_s15, q12_s63] = true := rfl
lemma h12_32 : checkCube ok4 q12_s32 [q12_s33, q12_s34, q12_s36, q12_s40, q12_s48, q12_s0] = true := rfl
lemma h12_33 : checkCube ok4 q12_s33 [q12_s32, q12_s35, q12_s37, q12_s41, q12_s49, q12_s1] = true := rfl
lemma h12_34 : checkCube ok4 q12_s34 [q12_s35, q12_s32, q12_s38, q12_s42, q12_s50, q12_s2] = true := rfl
lemma h12_35 : checkCube ok4 q12_s35 [q12_s34, q12_s33, q12_s39, q12_s43, q12_s51, q12_s3] = true := rfl
lemma h12_36 : checkCube ok4 q12_s36 [q12_s37, q12_s38, q12_s32, q12_s44, q12_s52, q12_s4] = true := rfl
lemma h12_37 : checkCube ok4 q12_s37 [q12_s36, q12_s39, q12_s33, q12_s45, q12_s53, q12_s5] = true := rfl
lemma h12_38 : checkCube ok4 q12_s38 [q12_s39, q12_s36, q12_s34, q12_s46, q12_s54, q12_s6] = true := rfl
lemma h12_39 : checkCube ok4 q12_s39 [q12_s38, q12_s37, q12_s35, q12_s47, q12_s55, q12_s7] = true := rfl
lemma h12_40 : checkCube ok4 q12_s40 [q12_s41, q12_s42, q12_s44, q12_s32, q12_s56, q12_s8] = true := rfl
lemma h12_41 : checkCube ok4 q12_s41 [q12_s40, q12_s43, q12_s45, q12_s33, q12_s57, q12_s9] = true := rfl
lemma h12_42 : checkCube ok4 q12_s42 [q12_s43, q12_s40, q12_s46, q12_s34, q12_s58, q12_s10] = true := rfl
lemma h12_43 : checkCube ok4 q12_s43 [q12_s42, q12_s41, q12_s47, q12_s35, q12_s59, q12_s11] = true := rfl
lemma h12_44 : checkCube ok4 q12_s44 [q12_s45, q12_s46, q12_s40, q12_s36, q12_s60, q12_s12] = true := rfl
lemma h12_45 : checkCube ok4 q12_s45 [q12_s44, q12_s47, q12_s41, q12_s37, q12_s61, q12_s13] = true := rfl
lemma h12_46 : checkCube ok4 q12_s46 [q12_s47, q12_s44, q12_s42, q12_s38, q12_s62, q12_s14] = true := rfl
lemma h12_47 : checkCube ok4 q12_s47 [q12_s46, q12_s45, q12_s43, q12_s39, q12_s63, q12_s15] = true := rfl
lemma h12_48 : checkCube ok4 q12_s48 [q12_s49, q12_s50, q12_s52, q12_s56, q12_s32, q12_s16] = true := rfl
lemma h12_49 : checkCube ok4 q12_s49 [q12_s48, q12_s51, q12_s53, q12_s57, q12_s33, q12_s17] = true := rfl
lemma h12_50 : checkCube ok4 q12_s50 [q12_s51, q12_s48, q12_s54, q12_s58, q12_s34, q12_s18] = true := rfl
lemma h12_51 : checkCube ok4 q12_s51 [q12_s50, q12_s49, q12_s55, q12_s59, q12_s35, q12_s19] = true := rfl
lemma h12_52 : checkCube ok4 q12_s52 [q12_s53, q12_s54, q12_s48, q12_s60, q12_s36, q12_s20] = true := rfl
lemma h12_53 : checkCube ok4 q12_s53 [q12_s52, q12_s55, q12_s49, q12_s61, q12_s37, q12_s21] = true := rfl
lemma h12_54 : checkCube ok4 q12_s54 [q12_s55, q12_s52, q12_s50, q12_s62, q12_s38, q12_s22] = true := rfl
lemma h12_55 : checkCube ok4 q12_s55 [q12_s54, q12_s53, q12_s51, q12_s63, q12_s39, q12_s23] = true := rfl
lemma h12_56 : checkCube ok4 q12_s56 [q12_s57, q12_s58, q12_s60, q12_s48, q12_s40, q12_s24] = true := rfl
lemma h12_57 : checkCube ok4 q12_s57 [q12_s56, q12_s59, q12_s61, q12_s49, q12_s41, q12_s25] = true := rfl
lemma h12_58 : checkCube ok4 q12_s58 [q12_s59, q12_s56, q12_s62, q12_s50, q12_s42, q12_s26] = true := rfl
lemma h12_59 : checkCube ok4 q12_s59 [q12_s58, q12_s57, q12_s63, q12_s51, q12_s43, q12_s27] = true := rfl
lemma h12_60 : checkCube ok4 q12_s60 [q12_s61, q12_s62, q12_s56, q12_s52, q12_s44, q12_s28] = true := rfl
lemma h12_61 : checkCube ok4 q12_s61 [q12_s60, q12_s63, q12_s57, q12_s53, q12_s45, q12_s29] = true := rfl
lemma h12_62 : checkCube ok4 q12_s62 [q12_s63, q12_s60, q12_s58, q12_s54, q12_s46, q12_s30] = true := rfl
lemma h12_63 : checkCube ok4 q12_s63 [q12_s62, q12_s61, q12_s59, q12_s55, q12_s47, q12_s31] = true := rfl
def treeL12 : BTree := .N (.N (.N (.N (.N (.N (q12_s0) (q12_s1)) (.N (q12_s2) (q12_s3))) (.N (.N (q12_s4) (q12_s5)) (.N (q12_s6) (q12_s7)))) (.N (.N (.N (q12_s8) (q12_s9)) (.N (q12_s10) (q12_s11))) (.N (.N (q12_s12) (q12_s13)) (.N (q12_s14) (q12_s15))))) (.N (.N (.N (.N (q12_s16) (q12_s17)) (.N (q12_s18) (q12_s19))) (.N (.N (q12_s20) (q12_s21)) (.N (q12_s22) (q12_s23)))) (.N (.N (.N (q12_s24) (q12_s25)) (.N (q12_s26) (q12_s27))) (.N (.N (q12_s28) (q12_s29)) (.N (q12_s30) (q12_s31)))))) (.N (.N (.N (.N (.N (q12_s32) (q12_s33)) (.N (q12_s34) (q12_s35))) (.N (.N (q12_s36) (q12_s37)) (.N (q12_s38) (q12_s39)))) (.N (.N (.N (q12_s40) (q12_s41)) (.N (q12_s42) (q12_s43))) (.N (.N (q12_s44) (q12_s45)) (.N (q12_s46) (q12_s47))))) (.N (.N (.N (.N (q12_s48) (q12_s49)) (.N (q12_s50) (q12_s51))) (.N (.N (q12_s52) (q12_s53)) (.N (q12_s54) (q12_s55)))) (.N (.N (.N (q12_s56) (q12_s57)) (.N (q12_s58) (q12_s59))) (.N (.N (q12_s60) (q12_s61)) (.N (q12_s62) (q12_s63))))))
lemma wf_treeL12 : treeL12.wf 12 = true := rfl
lemma chk_treeL12 : checkCube ok4 treeL12 [] = true := checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (h12_0) (h12_1)) (checkCube_N ok4 _ _ _ (h12_2) (h12_3))) (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (h12_4) (h12_5)) (checkCube_N ok4 _ _ _ (h12_6) (h12_7)))) (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (h12_8) (h12_9)) (checkCube_N ok4 _ _ _ (h12_10) (h12_11))) (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (h12_12) (h12_13)) (checkCube_N ok4 _ _ _ (h12_14) (h12_15))))) (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (h12_16) (h12_17)) (checkCube_N ok4 _ _ _ (h12_18) (h12_19))) (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (h12_20) (h12_21)) (checkCube_N ok4 _ _ _ (h12_22) (h12_23)))) (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (h12_24) (h12_25)) (checkCube_N ok4 _ _ _ (h12_26) (h12_27))) (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (h12_28) (h12_29)) (checkCube_N ok4 _ _ _ (h12_30) (h12_31)))))) (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (h12_32) (h12_33)) (checkCube_N ok4 _ _ _ (h12_34) (h12_35))) (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (h12_36) (h12_37)) (checkCube_N ok4 _ _ _ (h12_38) (h12_39)))) (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (h12_40) (h12_41)) (checkCube_N ok4 _ _ _ (h12_42) (h12_43))) (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (h12_44) (h12_45)) (checkCube_N ok4 _ _ _ (h12_46) (h12_47))))) (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (h12_48) (h12_49)) (checkCube_N ok4 _ _ _ (h12_50) (h12_51))) (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (h12_52) (h12_53)) (checkCube_N ok4 _ _ _ (h12_54) (h12_55)))) (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (h12_56) (h12_57)) (checkCube_N ok4 _ _ _ (h12_58) (h12_59))) (checkCube_N ok4 _ _ _ (checkCube_N ok4 _ _ _ (h12_60) (h12_61)) (checkCube_N ok4 _ _ _ (h12_62) (h12_63))))))
lemma cnt_treeL12_1 : countE 1 treeL12 = 55 := rfl
lemma cnt_treeL12_2 : countE 2 treeL12 = 33 := rfl
lemma cnt_treeL12_3 : countE 3 treeL12 = 9 := rfl
lemma cnt_treeL12_4 : countE 4 treeL12 = 1 := rfl

/-! ### Section 5: Nested S1 ⊆ S2 ⊆ S3 for d = 6 * (n + 1) and S4 for All Even d ≥ 4 -/

def S2H (d : ℕ) : Set (Fin d → Bool) :=
  {zeroVec d} ∪ {v : Fin d → Bool | ∃ i : ℕ, 2 * i + 1 < d ∧
    ∀ j : Fin d, v j = decide (j.val = 2 * i ∨ j.val = 2 * i + 1)}

lemma S2H_eq_S2 (p : ℕ) : S2H (2 * p) = S2 p := by
  ext v
  simp only [S2H, S2, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro (rfl | ⟨i, hi, hv⟩)
    · exact Or.inl rfl
    · right
      refine ⟨⟨i, by omega⟩, ?_⟩
      funext j
      exact (hv j).symm
  · rintro (rfl | ⟨i, rfl⟩)
    · exact Or.inl rfl
    · right
      refine ⟨i.val, by omega, fun j => rfl⟩

lemma S1_subset_S2H (d : ℕ) : S1 d ⊆ S2H d := fun _ hv => Or.inl hv

lemma S2H_ncard_even (p : ℕ) : (S2H (2 * p)).ncard = p + 1 := by
  rw [S2H_eq_S2, S2_ncard]

lemma S2H_percolates_even (p : ℕ) : PercolatesH (2 * p) 2 (S2H (2 * p)) := by
  rw [S2H_eq_S2]
  exact S2_percolates p

lemma S2H_6_subset_S3_6 : S2H 6 ⊆ {v : Fin 6 → Bool | getE (treeS3_6.get v) = 1} := by
  intro v hv
  simp only [S2H, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hv
  rcases hv with rfl | ⟨i, hi, hv⟩
  · decide
  · have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi3 with rfl | rfl | rfl
    · have hveq : v = pairVec 3 0 := funext hv
      rw [hveq]; decide
    · have hveq : v = pairVec 3 1 := funext hv
      rw [hveq]; decide
    · have hveq : v = pairVec 3 2 := funext hv
      rw [hveq]; decide

lemma treeL6_zero : getE (treeL6.get (zeroVec 6)) = 2 := by decide
lemma treeL6_p0 : getE (treeL6.get (pairVec 3 0)) = 3 := by decide
lemma treeL6_p1 : getE (treeL6.get (pairVec 3 1)) = 1 := by decide
lemma treeL6_p2 : getE (treeL6.get (pairVec 3 2)) = 2 := by decide

lemma exists_S3_mul6 : ∀ n : ℕ,
    ∃ S : Set (Fin (6 * (n + 1)) → Bool),
      S2H (6 * (n + 1)) ⊆ S ∧
      PercolatesH (6 * (n + 1)) 3 S ∧
      S.ncard = (n + 1) * (6 * (n + 1) + 3) + 1 := by
  intro n
  induction n with
  | zero =>
    refine ⟨{v : Fin 6 → Bool | getE (treeS3_6.get v) = 1}, S2H_6_subset_S3_6, ?_, ?_⟩
    · exact percolates_of_BTree (by omega) treeS3_6 wf_treeS3_6 chk_treeS3_6
    · rw [countE_eq 1 treeS3_6 wf_treeS3_6, cnt_treeS3_6]
  | succ n ih =>
    obtain ⟨S3, hS2sub, hS3perc, hS3card⟩ := ih
    let m := 6 * (n + 1)
    let ell : (Fin 6 → Bool) → ℕ := fun x => getE (treeL6.get x)
    let Sfam : ℕ → Set (Fin m → Bool) := fun i =>
      match i with
      | 1 => S1 m
      | 2 => S2H m
      | _ => S3
    have hW := liftWitness3_of_BTree treeL6 wf_treeL6 chk_treeL6
    have hPercFam : ∀ i : ℕ, 1 ≤ i → i ≤ 3 → PercolatesH m i (Sfam i) := by
      intro i hi1 hi3
      have hi : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hi with rfl | rfl | rfl
      · exact S1_percolates m
      · show PercolatesH (6 * (n + 1)) 2 (S2H (6 * (n + 1)))
        have hm : 6 * (n + 1) = 2 * (3 * (n + 1)) := by ring
        rw [hm]
        exact S2H_percolates_even (3 * (n + 1))
      · exact hS3perc
    have hMonoFam : ∀ i j : ℕ, 1 ≤ i → i ≤ j → j < 3 → Sfam i ⊆ Sfam j := by
      intro i j hi1 hij hj3
      have hij' : (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) := by omega
      rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact subset_rfl
      · exact S1_subset_S2H m
      · exact subset_rfl
    let A : Set (Fin (6 + m) → Bool) :=
      {v | 1 ≤ ell (splitL v) ∧ splitR v ∈ Sfam (ell (splitL v))}
    have hAperc : PercolatesH (6 + m) 3 A :=
      lift_percolates ell (T3Of treeL6) hW Sfam hPercFam hMonoFam
    have hAcard : A.ncard = (n + 2) * (6 * (n + 2) + 3) + 1 := by
      have hell : ∀ x, ell x ≤ 3 := fun x => (hW x).1
      rw [lift_ncard ell hell Sfam]
      have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
      rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      have hc1 : {x : Fin 6 → Bool | ell x = 1}.ncard = 5 := by
        rw [countE_eq 1 treeL6 wf_treeL6, cnt_treeL6_1]
      have hc2 : {x : Fin 6 → Bool | ell x = 2}.ncard = 4 := by
        rw [countE_eq 2 treeL6 wf_treeL6, cnt_treeL6_2]
      have hc3 : {x : Fin 6 → Bool | ell x = 3}.ncard = 1 := by
        rw [countE_eq 3 treeL6 wf_treeL6, cnt_treeL6_3]
      have hs1 : (Sfam 1).ncard = 1 := S1_ncard m
      have hs2 : (Sfam 2).ncard = 3 * (n + 1) + 1 := by
        show (S2H (6 * (n + 1))).ncard = 3 * (n + 1) + 1
        have hm : 6 * (n + 1) = 2 * (3 * (n + 1)) := by ring
        rw [hm, S2H_ncard_even]
      have hs3 : (Sfam 3).ncard = (n + 1) * (6 * (n + 1) + 3) + 1 := hS3card
      rw [hc1, hc2, hc3, hs1, hs2, hs3]
      ring
    have hS2A : S2H (6 + m) ⊆ A := by
      intro v hv
      simp only [S2H, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hv
      simp only [A, Set.mem_ofPred_eq]
      rcases hv with rfl | ⟨i, hi, hv⟩
      · have hL : splitL (zeroVec (6 + m)) = zeroVec 6 := rfl
        have hR : splitR (zeroVec (6 + m)) = zeroVec m := rfl
        rw [hL, hR]
        have he2 : ell (zeroVec 6) = 2 := treeL6_zero
        rw [he2]
        exact ⟨by omega, Or.inl rfl⟩
      · by_cases hi3 : i < 3
        · have hR : splitR v = zeroVec m := by
            funext j
            simp only [splitR, zeroVec, hv]
            have hne : ¬ (6 + j.val = 2 * i ∨ 6 + j.val = 2 * i + 1) := by omega
            simp [hne]
          have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          rcases hi_cases with rfl | rfl | rfl
          · have hL : splitL v = pairVec 3 0 := by
              funext j; simp only [splitL, pairVec, hv]; rfl
            rw [hL, hR]
            have he3 : ell (pairVec 3 0) = 3 := treeL6_p0
            rw [he3]
            exact ⟨by omega, hS2sub (Or.inl rfl)⟩
          · have hL : splitL v = pairVec 3 1 := by
              funext j; simp only [splitL, pairVec, hv]; rfl
            rw [hL, hR]
            have he1 : ell (pairVec 3 1) = 1 := treeL6_p1
            rw [he1]
            exact ⟨by omega, rfl⟩
          · have hL : splitL v = pairVec 3 2 := by
              funext j; simp only [splitL, pairVec, hv]; rfl
            rw [hL, hR]
            have he2 : ell (pairVec 3 2) = 2 := treeL6_p2
            rw [he2]
            exact ⟨by omega, Or.inl rfl⟩
        · have hL : splitL v = zeroVec 6 := by
            funext j
            simp only [splitL, zeroVec, hv]
            have hne : ¬ (j.val = 2 * i ∨ j.val = 2 * i + 1) := by omega
            simp [hne]
          have hR : splitR v ∈ S2H m := by
            right
            refine ⟨i - 3, by omega, fun j => ?_⟩
            simp only [splitR, hv]
            have hiff : (6 + j.val = 2 * i ∨ 6 + j.val = 2 * i + 1) ↔
                (j.val = 2 * (i - 3) ∨ j.val = 2 * (i - 3) + 1) := by omega
            simp [hiff]
          rw [hL]
          have he2 : ell (zeroVec 6) = 2 := treeL6_zero
          rw [he2]
          exact ⟨by omega, hR⟩
    have hdim : 6 + m = 6 * (n + 1 + 1) := by dsimp [m]; ring
    rw [← hdim]
    exact ⟨A, hS2A, hAperc, by rw [hAcard, hdim]⟩

def Mval (d : ℕ) : ℕ := (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1

lemma Mval_exact_even (d : ℕ) (he : Even d) :
    24 * (Mval d - 1) = d * (d ^ 2 + 3 * d + 14) := by
  rcases he with ⟨k, rfl⟩
  have hdiv : 24 ∣ (k + k) * ((k + k) ^ 2 + 3 * (k + k) + 14) := by
    have hmod : ((k + k) * ((k + k) ^ 2 + 3 * (k + k) + 14)) % 24 = 0 := by
      have heq : (k + k) * ((k + k) ^ 2 + 3 * (k + k) + 14) =
          8 * k ^ 3 + 12 * k ^ 2 + 28 * k := by ring
      rw [heq]
      have h6 : 6 ∣ k * (2 * k ^ 2 + 3 * k + 7) := by
        have h2 : 2 ∣ k * (2 * k ^ 2 + 3 * k + 7) := by
          rcases Nat.even_or_odd k with ⟨a, rfl⟩ | ⟨a, rfl⟩
          · exact ⟨a * (2 * (a + a) ^ 2 + 3 * (a + a) + 7), by ring⟩
          · exact ⟨(2 * a + 1) * (4 * a ^ 2 + 7 * a + 6), by ring⟩
        have h3 : 3 ∣ k * (2 * k ^ 2 + 3 * k + 7) := by
          have hdecomp : ∃ q, k = 3 * q ∨ k = 3 * q + 1 ∨ k = 3 * q + 2 := ⟨k / 3, by omega⟩
          rcases hdecomp with ⟨q, rfl | rfl | rfl⟩
          · exact ⟨q * (2 * (3 * q) ^ 2 + 3 * (3 * q) + 7), by ring⟩
          · exact ⟨(3 * q + 1) * (6 * q ^ 2 + 7 * q + 4), by ring⟩
          · exact ⟨(3 * q + 2) * (6 * q ^ 2 + 11 * q + 7), by ring⟩
        exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2 h3
      rcases h6 with ⟨q, hq⟩
      have h24 : 8 * k ^ 3 + 12 * k ^ 2 + 28 * k = 24 * q := by
        calc 8 * k ^ 3 + 12 * k ^ 2 + 28 * k = 4 * (k * (2 * k ^ 2 + 3 * k + 7)) := by ring
          _ = 4 * (6 * q) := by rw [hq]
          _ = 24 * q := by ring
      rw [h24]
      exact Nat.mul_mod_right 24 q
    exact Nat.dvd_of_mod_eq_zero hmod
  rcases hdiv with ⟨q, hq⟩
  simp only [Mval, hq, Nat.add_sub_cancel]
  have hdiv24 : (24 * q + 23) / 24 = q := by omega
  rw [hdiv24]

lemma Mval_step4 (m : ℕ) (hm : 6 ∣ m) :
    Mval (4 + m) = Mval m + 3 * (m * (m + 3) / 6 + 1) + 3 * (m / 2 + 1) + 1 := by
  rcases hm with ⟨q, rfl⟩
  have h1 := Mval_exact_even (6 * q) ⟨3 * q, by ring⟩
  have h2 := Mval_exact_even (4 + 6 * q) ⟨2 + 3 * q, by ring⟩
  have hq1 : 6 * q * (6 * q + 3) / 6 = q * (6 * q + 3) := by
    rw [show 6 * q * (6 * q + 3) = 6 * (q * (6 * q + 3)) by ring, Nat.mul_div_right _ (by omega)]
  have hq2 : 6 * q / 2 = 3 * q := by omega
  have hm1 : 1 ≤ Mval (6 * q) := by simp [Mval]
  have hm2 : 1 ≤ Mval (4 + 6 * q) := by simp [Mval]
  rw [hq1, hq2]
  have hmul : 24 * (Mval (4 + 6 * q) - 1) =
      24 * (Mval (6 * q) - 1 + 3 * (q * (6 * q + 3) + 1) + 3 * (3 * q + 1) + 1) := by
    rw [h2]
    have hlhs : 24 * (Mval (6 * q) - 1 + 3 * (q * (6 * q + 3) + 1) + 3 * (3 * q + 1) + 1) =
        24 * (Mval (6 * q) - 1) + 24 * (3 * (q * (6 * q + 3) + 1) + 3 * (3 * q + 1) + 1) := by ring
    rw [hlhs, h1]
    ring
  omega

lemma Mval_step8 (m : ℕ) (hm : 6 ∣ m) :
    Mval (8 + m) = Mval m + 6 * (m * (m + 3) / 6 + 1) + 14 * (m / 2 + 1) + 14 := by
  rcases hm with ⟨q, rfl⟩
  have h1 := Mval_exact_even (6 * q) ⟨3 * q, by ring⟩
  have h2 := Mval_exact_even (8 + 6 * q) ⟨4 + 3 * q, by ring⟩
  have hq1 : 6 * q * (6 * q + 3) / 6 = q * (6 * q + 3) := by
    rw [show 6 * q * (6 * q + 3) = 6 * (q * (6 * q + 3)) by ring, Nat.mul_div_right _ (by omega)]
  have hq2 : 6 * q / 2 = 3 * q := by omega
  have hm1 : 1 ≤ Mval (6 * q) := by simp [Mval]
  have hm2 : 1 ≤ Mval (8 + 6 * q) := by simp [Mval]
  rw [hq1, hq2]
  have hmul : 24 * (Mval (8 + 6 * q) - 1) =
      24 * (Mval (6 * q) - 1 + 6 * (q * (6 * q + 3) + 1) + 14 * (3 * q + 1) + 14) := by
    rw [h2]
    have hlhs : 24 * (Mval (6 * q) - 1 + 6 * (q * (6 * q + 3) + 1) + 14 * (3 * q + 1) + 14) =
        24 * (Mval (6 * q) - 1) + 24 * (6 * (q * (6 * q + 3) + 1) + 14 * (3 * q + 1) + 14) := by ring
    rw [hlhs, h1]
    ring
  omega

lemma Mval_step12 (m : ℕ) (hm : 6 ∣ m) :
    Mval (12 + m) = Mval m + 9 * (m * (m + 3) / 6 + 1) + 33 * (m / 2 + 1) + 55 := by
  rcases hm with ⟨q, rfl⟩
  have h1 := Mval_exact_even (6 * q) ⟨3 * q, by ring⟩
  have h2 := Mval_exact_even (12 + 6 * q) ⟨6 + 3 * q, by ring⟩
  have hq1 : 6 * q * (6 * q + 3) / 6 = q * (6 * q + 3) := by
    rw [show 6 * q * (6 * q + 3) = 6 * (q * (6 * q + 3)) by ring, Nat.mul_div_right _ (by omega)]
  have hq2 : 6 * q / 2 = 3 * q := by omega
  have hm1 : 1 ≤ Mval (6 * q) := by simp [Mval]
  have hm2 : 1 ≤ Mval (12 + 6 * q) := by simp [Mval]
  rw [hq1, hq2]
  have hmul : 24 * (Mval (12 + 6 * q) - 1) =
      24 * (Mval (6 * q) - 1 + 9 * (q * (6 * q + 3) + 1) + 33 * (3 * q + 1) + 55) := by
    rw [h2]
    have hlhs : 24 * (Mval (6 * q) - 1 + 9 * (q * (6 * q + 3) + 1) + 33 * (3 * q + 1) + 55) =
        24 * (Mval (6 * q) - 1) + 24 * (9 * (q * (6 * q + 3) + 1) + 33 * (3 * q + 1) + 55) := by ring
    rw [hlhs, h1]
    ring
  omega

lemma lift4_base {k : ℕ} (t : BTree) (hwf : t.wf k = true) (hchk : checkCube ok4 t [] = true) :
    ∃ S : Set (Fin k → Bool),
      PercolatesH k 4 S ∧
      S.ncard = countE 1 t + countE 2 t + countE 3 t + countE 4 t := by
  let ell : (Fin k → Bool) → ℕ := fun x => getE (t.get x)
  have hW := liftWitness4_of_BTree t hwf hchk
  let Sfam : ℕ → Set (Fin 0 → Bool) := fun _ => Set.univ
  have hPercFam : ∀ i : ℕ, 1 ≤ i → i ≤ 4 → PercolatesH 0 i (Sfam i) :=
    fun _ _ _ v => ⟨0, Set.mem_univ v⟩
  have hMonoFam : ∀ i j : ℕ, 1 ≤ i → i ≤ j → j < 4 → Sfam i ⊆ Sfam j :=
    fun _ _ _ _ _ => subset_rfl
  let A := {v : Fin (k + 0) → Bool | 1 ≤ ell (splitL v) ∧ splitR v ∈ Sfam (ell (splitL v))}
  have hAperc : PercolatesH (k + 0) 4 A :=
    lift_percolates ell (T4Of t) hW Sfam hPercFam hMonoFam
  have hAcard : A.ncard = countE 1 t + countE 2 t + countE 3 t + countE 4 t := by
    rw [lift_ncard ell (fun x => (hW x).1) Sfam]
    have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have huniv : (Set.univ : Set (Fin 0 → Bool)).ncard = 1 := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]; simp
    simp only [Sfam, huniv, mul_one]
    rw [countE_eq 1 t hwf, countE_eq 2 t hwf, countE_eq 3 t hwf, countE_eq 4 t hwf]
    ring
  exact ⟨A, hAperc, hAcard⟩

lemma lift4_step {k : ℕ} (t : BTree) (hwf : t.wf k = true) (hchk : checkCube ok4 t [] = true)
    (n : ℕ) (S4 : Set (Fin (6 * (n + 1)) → Bool))
    (hS4perc : PercolatesH (6 * (n + 1)) 4 S4) (hS4card : S4.ncard = Mval (6 * (n + 1))) :
    ∃ S : Set (Fin (k + 6 * (n + 1)) → Bool),
      PercolatesH (k + 6 * (n + 1)) 4 S ∧
      S.ncard = countE 1 t * 1 + countE 2 t * (3 * (n + 1) + 1) +
        countE 3 t * ((n + 1) * (6 * (n + 1) + 3) + 1) + countE 4 t * Mval (6 * (n + 1)) := by
  obtain ⟨S3, hS2sub, hS3perc, hS3card⟩ := exists_S3_mul6 n
  let m := 6 * (n + 1)
  let ell : (Fin k → Bool) → ℕ := fun x => getE (t.get x)
  have hW := liftWitness4_of_BTree t hwf hchk
  let Sfam : ℕ → Set (Fin m → Bool) := fun i =>
    match i with
    | 1 => S1 m
    | 2 => S2H m
    | 3 => S3
    | _ => S4
  have hPercFam : ∀ i : ℕ, 1 ≤ i → i ≤ 4 → PercolatesH m i (Sfam i) := by
    intro i hi1 hi4
    have hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hi with rfl | rfl | rfl | rfl
    · exact S1_percolates m
    · show PercolatesH (6 * (n + 1)) 2 (S2H (6 * (n + 1)))
      have hm : 6 * (n + 1) = 2 * (3 * (n + 1)) := by ring
      rw [hm]; exact S2H_percolates_even (3 * (n + 1))
    · exact hS3perc
    · exact hS4perc
  have hMonoFam : ∀ i j : ℕ, 1 ≤ i → i ≤ j → j < 4 → Sfam i ⊆ Sfam j := by
    intro i j hi1 hij hj4
    have hij' : (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨
        (i = 2 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) := by omega
    rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact subset_rfl
    · exact S1_subset_S2H m
    · exact (S1_subset_S2H m).trans hS2sub
    · exact subset_rfl
    · exact hS2sub
    · exact subset_rfl
  let A := {v : Fin (k + m) → Bool | 1 ≤ ell (splitL v) ∧ splitR v ∈ Sfam (ell (splitL v))}
  have hAperc : PercolatesH (k + m) 4 A :=
    lift_percolates ell (T4Of t) hW Sfam hPercFam hMonoFam
  have hAcard : A.ncard = countE 1 t * 1 + countE 2 t * (3 * (n + 1) + 1) +
      countE 3 t * ((n + 1) * (6 * (n + 1) + 3) + 1) + countE 4 t * Mval (6 * (n + 1)) := by
    rw [lift_ncard ell (fun x => (hW x).1) Sfam]
    have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hs1 : (Sfam 1).ncard = 1 := S1_ncard m
    have hs2 : (Sfam 2).ncard = 3 * (n + 1) + 1 := by
      show (S2H (6 * (n + 1))).ncard = 3 * (n + 1) + 1
      have hm : 6 * (n + 1) = 2 * (3 * (n + 1)) := by ring
      rw [hm, S2H_ncard_even]
    have hs3 : (Sfam 3).ncard = (n + 1) * (6 * (n + 1) + 3) + 1 := hS3card
    have hs4 : (Sfam 4).ncard = Mval (6 * (n + 1)) := hS4card
    rw [countE_eq 1 t hwf, countE_eq 2 t hwf, countE_eq 3 t hwf, countE_eq 4 t hwf,
      hs1, hs2, hs3, hs4]
    ring
  exact ⟨A, hAperc, hAcard⟩

lemma exists_S4_4 : ∃ S : Set (Fin 4 → Bool), PercolatesH 4 4 S ∧ S.ncard = Mval 4 := by
  obtain ⟨S, hP, hC⟩ := lift4_base treeL4 wf_treeL4 chk_treeL4
  refine ⟨S, hP, ?_⟩
  rw [hC, cnt_treeL4_1, cnt_treeL4_2, cnt_treeL4_3, cnt_treeL4_4]
  decide

lemma exists_S4_6 : ∃ S : Set (Fin 6 → Bool), PercolatesH 6 4 S ∧ S.ncard = Mval 6 := by
  refine ⟨{v : Fin 6 → Bool | getE (treeS4_6.get v) = 1}, ?_, ?_⟩
  · exact percolates_of_BTree (by omega) treeS4_6 wf_treeS4_6 chk_treeS4_6
  · rw [countE_eq 1 treeS4_6 wf_treeS4_6, cnt_treeS4_6]
    decide

lemma exists_S4_8 : ∃ S : Set (Fin 8 → Bool), PercolatesH 8 4 S ∧ S.ncard = Mval 8 := by
  obtain ⟨S, hP, hC⟩ := lift4_base treeL8 wf_treeL8 chk_treeL8
  refine ⟨S, hP, ?_⟩
  rw [hC, cnt_treeL8_1, cnt_treeL8_2, cnt_treeL8_3, cnt_treeL8_4]
  decide

lemma exists_S4_12 : ∃ S : Set (Fin 12 → Bool), PercolatesH 12 4 S ∧ S.ncard = Mval 12 := by
  obtain ⟨S, hP, hC⟩ := lift4_base treeL12 wf_treeL12 chk_treeL12
  refine ⟨S, hP, ?_⟩
  rw [hC, cnt_treeL12_1, cnt_treeL12_2, cnt_treeL12_3, cnt_treeL12_4]
  decide

lemma exists_S4_mul6 : ∀ n : ℕ,
    ∃ S : Set (Fin (6 * (n + 1)) → Bool), PercolatesH (6 * (n + 1)) 4 S ∧ S.ncard = Mval (6 * (n + 1)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact exists_S4_6
    | 1 => exact exists_S4_12
    | n + 2 =>
      obtain ⟨S4, hS4p, hS4c⟩ := ih n (by omega)
      obtain ⟨S, hSp, hSc⟩ := lift4_step treeL12 wf_treeL12 chk_treeL12 n S4 hS4p hS4c
      have hdim : 12 + 6 * (n + 1) = 6 * (n + 2 + 1) := by ring
      have hcard : S.ncard = Mval (12 + 6 * (n + 1)) := by
        rw [hSc, cnt_treeL12_1, cnt_treeL12_2, cnt_treeL12_3, cnt_treeL12_4,
          Mval_step12 (6 * (n + 1)) ⟨n + 1, rfl⟩]
        have h1 : 6 * (n + 1) * (6 * (n + 1) + 3) / 6 = (n + 1) * (6 * (n + 1) + 3) := by
          rw [show 6 * (n + 1) * (6 * (n + 1) + 3) = 6 * ((n + 1) * (6 * (n + 1) + 3)) by ring,
            Nat.mul_div_right _ (by omega)]
        have h2 : 6 * (n + 1) / 2 = 3 * (n + 1) := by omega
        rw [h1, h2]
        ring
      rw [← hdim]
      exact ⟨S, hSp, hcard⟩

lemma exists_S4_even (d : ℕ) (hd : 4 ≤ d) (he : Even d) :
    ∃ S : Set (Fin d → Bool), PercolatesH d 4 S ∧ S.ncard = Mval d := by
  have hmod : d % 6 = 0 ∨ d % 6 = 2 ∨ d % 6 = 4 := by
    rcases he with ⟨k, rfl⟩
    omega
  rcases hmod with h0 | h2 | h4
  · have hq : ∃ n : ℕ, d = 6 * (n + 1) := ⟨d / 6 - 1, by omega⟩
    rcases hq with ⟨n, rfl⟩
    exact exists_S4_mul6 n
  · by_cases hd8 : d = 8
    · subst hd8; exact exists_S4_8
    · have hq : ∃ n : ℕ, d = 8 + 6 * (n + 1) := ⟨(d - 8) / 6 - 1, by omega⟩
      rcases hq with ⟨n, rfl⟩
      obtain ⟨S4, hS4p, hS4c⟩ := exists_S4_mul6 n
      obtain ⟨S, hSp, hSc⟩ := lift4_step treeL8 wf_treeL8 chk_treeL8 n S4 hS4p hS4c
      refine ⟨S, hSp, ?_⟩
      rw [hSc, cnt_treeL8_1, cnt_treeL8_2, cnt_treeL8_3, cnt_treeL8_4,
        Mval_step8 (6 * (n + 1)) ⟨n + 1, rfl⟩]
      have h1 : 6 * (n + 1) * (6 * (n + 1) + 3) / 6 = (n + 1) * (6 * (n + 1) + 3) := by
        rw [show 6 * (n + 1) * (6 * (n + 1) + 3) = 6 * ((n + 1) * (6 * (n + 1) + 3)) by ring,
          Nat.mul_div_right _ (by omega)]
      have h2 : 6 * (n + 1) / 2 = 3 * (n + 1) := by omega
      rw [h1, h2]
      ring
  · by_cases hd4 : d = 4
    · subst hd4; exact exists_S4_4
    · have hq : ∃ n : ℕ, d = 4 + 6 * (n + 1) := ⟨(d - 4) / 6 - 1, by omega⟩
      rcases hq with ⟨n, rfl⟩
      obtain ⟨S4, hS4p, hS4c⟩ := exists_S4_mul6 n
      obtain ⟨S, hSp, hSc⟩ := lift4_step treeL4 wf_treeL4 chk_treeL4 n S4 hS4p hS4c
      refine ⟨S, hSp, ?_⟩
      rw [hSc, cnt_treeL4_1, cnt_treeL4_2, cnt_treeL4_3, cnt_treeL4_4,
        Mval_step4 (6 * (n + 1)) ⟨n + 1, rfl⟩]
      have h1 : 6 * (n + 1) * (6 * (n + 1) + 3) / 6 = (n + 1) * (6 * (n + 1) + 3) := by
        rw [show 6 * (n + 1) * (6 * (n + 1) + 3) = 6 * ((n + 1) * (6 * (n + 1) + 3)) by ring,
          Nat.mul_div_right _ (by omega)]
      have h2 : 6 * (n + 1) / 2 = 3 * (n + 1) := by omega
      rw [h1, h2]
      ring

end HypercubeH2

theorem OMA.solution : OMA.R_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube_R2.H2 := by
  intro d hd he
  obtain ⟨S, hP, hC⟩ := HypercubeH2.exists_S4_even d hd he
  obtain ⟨f, hinj, hle⟩ := HypercubeH2.rank_of_percolates hP
  refine ⟨f, hinj, hle.trans (le_of_eq hC)⟩
