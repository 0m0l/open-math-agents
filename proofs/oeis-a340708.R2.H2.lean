import OMAReductions.R_oeis_a340708_R2

/-!
OEIS A340708 (largest reduced denominator of a network of 19 or 20 unit resistors), step H2 of
oeis-a340708.R2: for 34 degree lists, every simple graph with that degree list has at most the stated
number of spanning trees (grounded Laplacian determinant).  Exhaustive search with symmetry pruning,
re-checked by the Lean kernel (`decide +kernel`); no outside certificate is trusted.

The checker library below (the `A340708F` namespace: tree counts, the code enumeration `ckG` and its
soundness theorems `class_bound` / `class_sb`, and `SBH`) is copied verbatim from the merged proof of
step H3 of oeis-a340708.R2 by AJ Ghergich with Claude Fable 5.2 (math-is-hard project).  The search
certificates for the 34 classes of H2 were generated for this file.
-/

namespace A340708F

open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def deg (w : V → V → ℕ) (A : Finset V) (a : V) : ℕ := ∑ c ∈ A.erase a, w a c

def gmat (w : V → V → ℕ) (A S : Finset V) : Matrix V V ℤ :=
  fun a b => if a ∈ S ∧ b ∈ S then (if a = b then (deg w A a : ℤ) else -(w a b : ℤ))
    else if a = b then 1 else 0

def tau (w : V → V → ℕ) (A : Finset V) (g : V) : ℤ := (gmat w A (A.erase g)).det

def Symm (w : V → V → ℕ) : Prop := ∀ a b, w a b = w b a

theorem det_eq_of_unit_row {M M' : Matrix V V ℤ} (y : V)
    (hy : ∀ b, M y b = if b = y then 1 else 0) (hy' : ∀ b, M' y b = if b = y then 1 else 0)
    (h : ∀ a b, b ≠ y → M a b = M' a b) : M.det = M'.det := by
  have key : ∀ N : Matrix V V ℤ, (∀ b, N y b = if b = y then 1 else 0) →
      N.det = (Matrix.of fun a b => if b = y then (if a = y then (1 : ℤ) else 0) else N a b).det := by
    intro N hN
    refine det_eq_of_forall_row_eq_smul_add_const (fun a => if a = y then 0 else N a y) y
      (by simp) ?_
    intro a b
    by_cases hay : a = y
    · subst hay
      by_cases hb : b = a
      · subst hb; simp [hN]
      · simp [hN, hb]
    · by_cases hb : b = y
      · subst hb; simp [hay]
      · simp [hay, hb, hN]
  rw [key M hy, key M' hy']
  congr 1
  ext a b
  by_cases hb : b = y
  · simp [hb]
  · simp [hb, h a b hb]

theorem gmat_row_not_mem {w : V → V → ℕ} {A S : Finset V} {a : V} (ha : a ∉ S) (b : V) :
    gmat w A S a b = if b = a then 1 else 0 := by
  unfold gmat
  simp only [ha, false_and, if_false]
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]

theorem gmat_full_symm {w : V → V → ℕ} (hw : Symm w) (A : Finset V) :
    (gmat w A A)ᵀ = gmat w A A := by
  ext a b
  simp only [transpose_apply]
  unfold gmat
  by_cases hab : a = b
  · subst hab; rfl
  · have hba : b ≠ a := Ne.symm hab
    by_cases h : a ∈ A ∧ b ∈ A
    · have h' : b ∈ A ∧ a ∈ A := ⟨h.2, h.1⟩
      simp [h, h', hab, hba, hw b a]
    · have h' : ¬(b ∈ A ∧ a ∈ A) := fun x => h ⟨x.2, x.1⟩
      simp [h, h', hab, hba]

theorem gmat_full_mulVec {w : V → V → ℕ} (A : Finset V) :
    (gmat w A A) *ᵥ (fun a => if a ∈ A then (1 : ℤ) else 0) = 0 := by
  ext a
  simp only [mulVec, dotProduct, Pi.zero_apply]
  by_cases ha : a ∈ A
  · have h1 : ∑ b, gmat w A A a b * (if b ∈ A then (1 : ℤ) else 0) = ∑ b ∈ A, gmat w A A a b := by
      have e : ∀ b, gmat w A A a b * (if b ∈ A then (1 : ℤ) else 0) =
          if b ∈ A then gmat w A A a b else 0 := by
        intro b; split_ifs <;> simp
      simp_rw [e]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, ← Finset.add_sum_erase _ _ ha]
    have h2 : gmat w A A a a = (deg w A a : ℤ) := by simp [gmat, ha]
    have h3 : ∑ b ∈ A.erase a, gmat w A A a b = -(deg w A a : ℤ) := by
      unfold deg
      push_cast
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro b hb
      have hb' : b ∈ A := Finset.mem_of_mem_erase hb
      have hne : a ≠ b := Ne.symm (Finset.ne_of_mem_erase hb)
      simp [gmat, ha, hb', hne]
    rw [h2, h3]; ring
  · refine Finset.sum_eq_zero ?_
    intro b _
    rw [gmat_row_not_mem ha]
    by_cases hb : b = a
    · subst hb; simp [ha]
    · simp [hb]

theorem tau_eq_adjugate {w : V → V → ℕ} {A : Finset V} {g : V} :
    tau w A g = adjugate (gmat w A A) g g := by
  rw [adjugate_apply]
  unfold tau
  refine det_eq_of_unit_row g ?_ ?_ ?_
  · intro b
    exact gmat_row_not_mem (by simp) b
  · intro b
    rw [updateRow_self]
    by_cases hb : b = g
    · subst hb; simp
    · simp [hb, Pi.single_apply]
  · intro a b hb
    by_cases ha : a = g
    · subst ha
      rw [updateRow_self, gmat_row_not_mem (by simp)]
      simp [hb, Pi.single_apply]
    · rw [updateRow_ne ha]
      unfold gmat
      simp [Finset.mem_erase, ha, hb]

theorem adjugate_col_const {w : V → V → ℕ} {A : Finset V} {g a : V} (hg : g ∈ A) (ha : a ∈ A) :
    adjugate (gmat w A A) a g = adjugate (gmat w A A) g g := by
  set K := gmat w A A with hK
  set one : V → ℤ := fun a => if a ∈ A then (1 : ℤ) else 0 with hone
  set K' := K.updateRow g (K g + Pi.single g 1) with hK'
  have hmul : K' *ᵥ one = Pi.single g 1 := by
    ext c
    by_cases hc : c = g
    · subst hc
      have h0 := congrFun (gmat_full_mulVec (w := w) A) c
      simp only [mulVec, dotProduct, Pi.zero_apply] at h0
      simp only [mulVec, dotProduct, hK', updateRow_self, Pi.add_apply, add_mul, Finset.sum_add_distrib,
        Pi.single_eq_same]
      have h0' : ∑ x, K c x * one x = 0 := h0
      rw [h0']
      simp [Pi.single_apply, hone, hg]
    · have h0 := congrFun (gmat_full_mulVec (w := w) A) c
      simp only [mulVec, dotProduct, Pi.zero_apply] at h0
      simp only [mulVec, dotProduct, hK', updateRow_ne hc]
      have h0' : ∑ x, K c x * one x = 0 := h0
      rw [h0']
      simp [Pi.single_apply, hc]
  have hadj : ∀ c, adjugate K' c g = adjugate K c g := by
    intro c
    rw [adjugate_apply, adjugate_apply, hK', updateRow_idem]
  have hcol : ∀ c, c ∈ A → adjugate K' c g = K'.det := by
    intro c hc
    have h1 : (adjugate K' * K') *ᵥ one = K'.det • one := by
      rw [adjugate_mul, smul_mulVec, one_mulVec]
    rw [← mulVec_mulVec, hmul] at h1
    have h2 := congrFun h1 c
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    rw [Finset.sum_eq_single g] at h2
    · simpa [hone, hc] using h2
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro h; exact absurd (Finset.mem_univ g) h
  rw [← hadj a, ← hadj g, hcol a ha, hcol g hg]

theorem tau_ground {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {g g' : V} (hg : g ∈ A)
    (hg' : g' ∈ A) : tau w A g = tau w A g' := by
  rw [tau_eq_adjugate, tau_eq_adjugate]
  have hsymm : ∀ a b, adjugate (gmat w A A) a b = adjugate (gmat w A A) b a := by
    intro a b
    have := adjugate_transpose (gmat w A A)
    rw [gmat_full_symm hw] at this
    have h2 := congrFun (congrFun this a) b
    simpa [transpose_apply] using h2.symm
  rw [← adjugate_col_const (w := w) hg hg', hsymm g' g, adjugate_col_const (w := w) hg' hg]

end A340708F

namespace A340708F

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def degs (w : V → V → ℕ) (A : Finset V) : Multiset ℕ := A.val.map (deg w A)

def Simple (w : V → V → ℕ) (A : Finset V) : Prop := ∀ a ∈ A, ∀ b ∈ A, a ≠ b → w a b ≤ 1

end A340708F

namespace A340708F.Enum

structure Cls where
  v : Nat
  P : Nat
  pairs : List (Nat × Nat)
  inc : List (List Nat)
  degs : List Nat

def pos (v i j : Nat) : Nat := i * v - i * (i + 1) / 2 + (j - i - 1)

def upos (v a b : Nat) : Nat := bif Nat.blt a b then pos v a b else pos v b a

def nb (c k : Nat) : Nat := Nat.mod (Nat.shiftRight c k) 2

def pb (p b q : Nat) : Nat := nb b (Nat.sub (Nat.sub p 1) q)

def ones (p b : Nat) : List Nat → Nat
  | [] => 0
  | q :: qs => bif Nat.blt q p then Nat.add (pb p b q) (ones p b qs) else ones p b qs

def decd (p : Nat) : List Nat → Nat
  | [] => 0
  | q :: qs => bif Nat.blt q p then Nat.add (decd p qs) 1 else decd p qs

def ovr (C : Cls) (p b i : Nat) : Bool :=
  Nat.blt (C.degs.getD i 0) (ones p b (C.inc.getD i [])) ||
    Nat.blt (Nat.sub (Nat.sub C.v 1) (C.degs.getD i 0))
      (Nat.sub (decd p (C.inc.getD i [])) (ones p b (C.inc.getD i [])))

def sg (s i : Nat) : Nat := Nat.mod (Nat.shiftRight s (Nat.mul 4 i)) 16

def permOK (C : Cls) (s : Nat) : Bool :=
  (List.range C.v).all (fun i =>
    Nat.blt (sg s i) C.v && Nat.beq (C.degs.getD (sg s i) 0) (C.degs.getD i 0)) &&
  (List.range C.v).all (fun i => (List.range C.v).all (fun j =>
    Nat.beq i j || !(Nat.beq (sg s i) (sg s j))))

def walk (v s p b : Nat) : List (Nat × Nat) → Nat → Bool
  | [], _ => false
  | (i, j) :: rest, q =>
    bif Nat.blt q p then
      bif Nat.blt (upos v (sg s i) (sg s j)) p then
        bif Nat.beq (pb p b q) (pb p b (upos v (sg s i) (sg s j))) then
          walk v s p b rest (Nat.add q 1)
        else Nat.beq (pb p b q) 1
      else false
    else false

def symCheck (C : Cls) (s p b : Nat) : Bool := permOK C s && walk C.v s p b C.pairs 0

def zipW (p ci : Nat) : List Nat → List Nat → List Nat
  | w :: ws, cj :: cs => Nat.add (Nat.mul p w) (Nat.mul ci cj) :: zipW p ci ws cs
  | _, _ => []

def elimRows (p : Nat) : List Nat → List (List Nat) → List (List Nat)
  | ci :: c', r :: rs => zipW p ci r c' :: elimRows p c' rs
  | _, _ => []

def elimMu (p mu0 : Nat) : List Nat → List Nat → List Nat
  | m :: ms, ci :: cs => Nat.add (Nat.mul p m) (Nat.mul ci mu0) :: elimMu p mu0 ms cs
  | _, _ => []

def sumL : List Nat → Nat
  | [] => 0
  | a :: l => Nat.add a (sumL l)

def detQ : Nat → List Nat → List (List Nat) → Nat × Nat
  | 0, _, _ => (0, 0)
  | fuel + 1, m0 :: ms, c :: rs =>
    bif Nat.beq (Nat.add m0 (sumL c)) 0 then (0, 1) else
    match ms with
    | [] => (m0, 1)
    | _ :: _ =>
      ((detQ fuel (elimMu (Nat.add m0 (sumL c)) m0 ms c) (elimRows (Nat.add m0 (sumL c)) c rs)).1,
       Nat.mul (detQ fuel (elimMu (Nat.add m0 (sumL c)) m0 ms c) (elimRows (Nat.add m0 (sumL c)) c rs)).2
         (Nat.pow (Nat.add m0 (sumL c)) (Nat.sub ms.length 1)))
  | _ + 1, _, _ => (0, 0)

def rowOf (v P c i : Nat) : List Nat :=
  (List.range' (i + 1) (v - 1 - i)).map (fun j => nb c (Nat.sub (Nat.sub P 1) (pos v i j)))

def rowsOf (v P c : Nat) : List (List Nat) := (List.range v).map (rowOf v P c)

def tauLe (C : Cls) (B c : Nat) : Bool :=
  match rowsOf C.v C.P c with
  | mus :: rs =>
    Nat.blt 0 (detQ C.v mus rs).2 && Nat.ble (detQ C.v mus rs).1 (Nat.mul B (detQ C.v mus rs).2)
  | [] => false

def leafCheck (C : Cls) (B : Nat) (exc : List Nat) (c : Nat) : Bool :=
  tauLe C B c || exc.contains c

inductive Step where
  | stop (certs : List Nat)
  | fail
  | cont (certs : List Nat)

def nodeStep (C : Cls) (p b hi hj : Nat) (certs : List Nat) : Step :=
  bif ovr C p b hi || ovr C p b hj then Step.stop certs else
  match certs with
  | [] => Step.cont []
  | c :: cs =>
    bif Nat.beq (Nat.mod c 1048576) 0 then
      (bif symCheck C (Nat.div c 1048576) p b then Step.stop cs else Step.fail)
    else Step.cont (Nat.sub c 1 :: cs)

def visit (C : Cls) (B : Nat) (exc : List Nat) :
    List (Nat × Nat) → Nat → Nat → Nat → Nat → List Nat → Option (List Nat)
  | [], p, b, hi, hj, certs =>
    match nodeStep C p b hi hj certs with
    | Step.stop r => some r
    | Step.fail => none
    | Step.cont certs' => bif leafCheck C B exc b then some certs' else none
  | (i, j) :: rest, p, b, hi, hj, certs =>
    match nodeStep C p b hi hj certs with
    | Step.stop r => some r
    | Step.fail => none
    | Step.cont certs' =>
      match visit C B exc rest (Nat.add p 1) (Nat.mul 2 b) i j certs' with
      | none => none
      | some c1 => visit C B exc rest (Nat.add p 1) (Nat.add (Nat.mul 2 b) 1) i j c1

def wf (C : Cls) : Bool :=
  Nat.blt 1 C.v && Nat.blt C.v 16 && Nat.beq C.pairs.length C.P && Nat.beq C.degs.length C.v &&
  Nat.beq C.inc.length C.v &&
  (List.range C.v).all (fun i => (List.range C.v).all (fun j =>
    !(Nat.blt i j) || (Nat.blt (pos C.v i j) C.P && Nat.beq (C.pairs.getD (pos C.v i j) (0, 0)).1 i &&
      Nat.beq (C.pairs.getD (pos C.v i j) (0, 0)).2 j))) &&
  (List.range C.P).all (fun q =>
    Nat.blt (C.pairs.getD q (0, 0)).1 (C.pairs.getD q (0, 0)).2 &&
    Nat.blt (C.pairs.getD q (0, 0)).2 C.v &&
    Nat.beq (pos C.v (C.pairs.getD q (0, 0)).1 (C.pairs.getD q (0, 0)).2) q) &&
  (List.range C.v).all (fun i =>
    C.inc.getD i [] == ((List.range C.v).filter (fun j => !(Nat.beq j i))).map (fun j => upos C.v i j))

def lapSum (C : Cls) (c : Nat) (ys : List Nat) (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js =>
    bif Nat.beq j i then lapSum C c ys i js
    else Nat.add (Nat.mul (nb c (Nat.sub (Nat.sub C.P 1) (upos C.v i j))) (ys.getD j 0))
      (lapSum C c ys i js)

def degSum (C : Cls) (c : Nat) (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js =>
    bif Nat.beq j i then degSum C c i js
    else Nat.add (nb c (Nat.sub (Nat.sub C.P 1) (upos C.v i j))) (degSum C c i js)

def pairOK (C : Cls) (T c a b : Nat) (cert : Nat × Nat × List Nat) : Bool :=
  Nat.blt 0 cert.1 && Nat.blt 0 cert.2.1 && Nat.ble cert.2.1 T &&
  Nat.ble (cert.2.2.getD b 0) (cert.2.2.getD a 0) &&
  Nat.beq (Nat.mod (Nat.mul cert.2.1 (Nat.sub (cert.2.2.getD a 0) (cert.2.2.getD b 0))) cert.1) 0 &&
  (List.range C.v).all (fun i => Nat.beq i b ||
    Nat.beq (Nat.mul (degSum C c i (List.range C.v)) (cert.2.2.getD i 0))
      (Nat.add (lapSum C c cert.2.2 i (List.range C.v)) (bif Nat.beq i a then cert.1 else 0)))

def pairsOK (C : Cls) (T c : Nat) : List (Nat × Nat) → List (Nat × Nat × List Nat) → Bool
  | [], [] => true
  | (a, b) :: ps, cert :: cs => pairOK C T c a b cert && pairsOK C T c ps cs
  | _, _ => false

def excOK (C : Cls) (T c : Nat) (certs : List (Nat × Nat × List Nat)) : Bool :=
  pairsOK C T c C.pairs certs

end A340708F.Enum

namespace A340708F

open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def gmatW (μ : V → ℕ) (w : V → V → ℕ) (S : Finset V) : Matrix V V ℤ :=
  fun a b => if a ∈ S ∧ b ∈ S then
      (if a = b then ((μ a + ∑ c ∈ S.erase a, w a c : ℕ) : ℤ) else -(w a b : ℤ))
    else if a = b then 1 else 0

def detW (μ : V → ℕ) (w : V → V → ℕ) (S : Finset V) : ℤ := (gmatW μ w S).det

theorem gmatW_diag {μ : V → ℕ} {w : V → V → ℕ} {S : Finset V} {a : V} (ha : a ∈ S) :
    gmatW μ w S a a = ((μ a + ∑ c ∈ S.erase a, w a c : ℕ) : ℤ) := by
  simp [gmatW, ha]

theorem gmatW_off {μ : V → ℕ} {w : V → V → ℕ} {S : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) : gmatW μ w S a b = -(w a b : ℤ) := by
  simp [gmatW, ha, hb, hab]

theorem gmatW_out {μ : V → ℕ} {w : V → V → ℕ} {S : Finset V} {a b : V} (h : ¬(a ∈ S ∧ b ∈ S)) :
    gmatW μ w S a b = if a = b then 1 else 0 := by
  unfold gmatW
  rw [if_neg h]

theorem tau_eq_detW {w : V → V → ℕ} {A : Finset V} {g : V} (hg : g ∈ A) :
    tau w A g = detW (fun a => w a g) w (A.erase g) := by
  unfold tau detW
  congr 1
  ext a b
  unfold gmat gmatW
  by_cases h : a ∈ A.erase g ∧ b ∈ A.erase g
  · rw [if_pos h, if_pos h]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, if_pos rfl]
      congr 1
      unfold deg
      have hga : g ∈ A.erase a :=
        Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase h.1).symm, hg⟩
      rw [← Finset.add_sum_erase _ _ hga]
      have e : (A.erase a).erase g = (A.erase g).erase a := by
        ext x; simp only [Finset.mem_erase]; tauto
      rw [e]
    · rw [if_neg hab, if_neg hab]
  · rw [if_neg h, if_neg h]

theorem detW_empty (μ : V → ℕ) (w : V → V → ℕ) : detW μ w ∅ = 1 := by
  unfold detW
  have : gmatW μ w ∅ = 1 := by
    ext a b
    rw [gmatW_out (by simp)]
    simp [Matrix.one_apply]
  rw [this, det_one]

def pivot (μ : V → ℕ) (w : V → V → ℕ) (S : Finset V) (x : V) : ℕ := μ x + ∑ c ∈ S.erase x, w x c

def elimW (p : ℕ) (w : V → V → ℕ) (x : V) : V → V → ℕ := fun a b => p * w a b + w a x * w x b

def elimMuF (p : ℕ) (μ : V → ℕ) (w : V → V → ℕ) (x : V) : V → ℕ := fun a => p * μ a + w a x * μ x

theorem detW_eq_zero_of_pivot {μ : V → ℕ} {w : V → V → ℕ} {S : Finset V} {x : V} (hx : x ∈ S)
    (hp : pivot μ w S x = 0) : detW μ w S = 0 := by
  unfold detW
  refine det_eq_zero_of_row_eq_zero x ?_
  intro b
  unfold pivot at hp
  by_cases hb : b ∈ S
  · by_cases hxb : x = b
    · subst hxb
      rw [gmatW_diag hx, hp]; rfl
    · rw [gmatW_off hx hb hxb]
      have hmem : b ∈ S.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxb, hb⟩
      have h1 : w x b ≤ ∑ c ∈ S.erase x, w x c :=
        Finset.single_le_sum (f := fun c => w x c) (fun _ _ => Nat.zero_le _) hmem
      have : w x b = 0 := by omega
      simp [this]
  · have hxb : x ≠ b := fun e => hb (e ▸ hx)
    rw [gmatW_out (fun h => hb h.2)]
    simp [hxb]

theorem detW_elim {μ : V → ℕ} {w : V → V → ℕ} {S : Finset V} {x : V} (hx : x ∈ S) :
    ((pivot μ w S x : ℕ) : ℤ) ^ (S.card - 1) * detW μ w S =
      ((pivot μ w S x : ℕ) : ℤ) *
        detW (elimMuF (pivot μ w S x) μ w x) (elimW (pivot μ w S x) w x) (S.erase x) := by
  generalize hp : pivot μ w S x = p
  set M := gmatW μ w S with hM
  set T := S.erase x with hT
  set M₃ := gmatW (elimMuF p μ w x) (elimW p w x) T with hM₃
  let k : V → ℤ := fun a => if a ∈ T then (p : ℤ) else 1
  let c : V → ℤ := fun a => if a ∈ T then (w a x : ℤ) else 0
  let M₁ : Matrix V V ℤ := Matrix.of fun a b => k a * M a b
  let M₂ : Matrix V V ℤ := fun a b => M₁ a b + c a * M₁ x b
  have hxT : x ∉ T := by simp [hT]
  have hMxx : M x x = (p : ℤ) := by
    rw [hM, gmatW_diag hx, ← hp]; rfl
  have d1 : M₁.det = (p : ℤ) ^ (S.card - 1) * M.det := by
    rw [show M₁.det = (∏ a, k a) * M.det from det_mul_column k M]
    congr 1
    simp only [k]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hT, Finset.card_erase_of_mem hx]
  have d2 : M₂.det = M₁.det :=
    det_eq_of_forall_row_eq_smul_add_const c x (by simp [c, hxT]) (fun _ _ => rfl)
  have hM₁x : ∀ b, M₁ x b = M x b := by
    intro b
    simp [M₁, k, hxT]

  have hrowx : ∀ b, M₂ x b = M x b := by
    intro b
    simp [M₂, c, hxT, hM₁x]
  have hout : ∀ a b, a ∉ T → a ≠ x → M₂ a b = if a = b then 1 else 0 := by
    intro a b ha hax
    have haS : a ∉ S := fun h => ha (Finset.mem_erase.mpr ⟨hax, h⟩)
    simp only [M₂, M₁, c, k, ha, if_false, Matrix.of_apply, one_mul, zero_mul, add_zero]
    rw [hM, gmatW_out (fun h => haS h.1)]
  have hin : ∀ a b, a ∈ T → M₂ a b = (p : ℤ) * M a b + (w a x : ℤ) * M x b := by
    intro a b ha
    simp only [M₂, M₁, c, k, ha, if_true, Matrix.of_apply, hxT, if_false, one_mul]
  have hcolx : ∀ a, M₂ a x = if a = x then (p : ℤ) else 0 := by
    intro a
    by_cases hax : a = x
    · subst hax; rw [hrowx, hMxx]; simp
    · by_cases haT : a ∈ T
      · have haS : a ∈ S := Finset.mem_of_mem_erase haT
        rw [hin a x haT, hMxx, hM, gmatW_off haS hx hax, if_neg hax]
        ring
      · rw [hout a x haT hax]
        simp [hax]
  have hmain : ∀ a b, a ≠ x → b ≠ x → M₂ a b = M₃ a b := by
    intro a b hax hbx
    by_cases haT : a ∈ T
    · have haS : a ∈ S := Finset.mem_of_mem_erase haT
      rw [hin a b haT]
      by_cases hbT : b ∈ T
      · have hbS : b ∈ S := Finset.mem_of_mem_erase hbT
        by_cases hab : a = b
        · subst hab
          rw [hM, hM₃, gmatW_diag haS, gmatW_off hx haS (Ne.symm hax), gmatW_diag haT]
          have hxa : x ∈ S.erase a := Finset.mem_erase.mpr ⟨Ne.symm hax, hx⟩
          have e1 : (S.erase a).erase x = T.erase a := by
            ext z; simp only [hT, Finset.mem_erase]; tauto
          have h1 : ∑ c ∈ S.erase a, w a c = w a x + ∑ c ∈ T.erase a, w a c := by
            rw [← Finset.add_sum_erase _ _ hxa, e1]
          have h2 : p = μ x + (w x a + ∑ c ∈ T.erase a, w x c) := by
            rw [← hp]; unfold pivot
            rw [← Finset.add_sum_erase _ _ haT]
          have h3 : ∑ c ∈ T.erase a, elimW p w x a c =
              p * ∑ c ∈ T.erase a, w a c + w a x * ∑ c ∈ T.erase a, w x c := by
            unfold elimW
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          rw [h1, h3]
          unfold elimMuF
          have h2' : (p : ℤ) = (μ x : ℤ) + ((w x a : ℤ) + ((∑ c ∈ T.erase a, w x c : ℕ) : ℤ)) := by
            exact_mod_cast h2
          push_cast
          push_cast at h2'
          linear_combination (w a x : ℤ) * h2'
        · rw [hM, hM₃, gmatW_off haS hbS hab, gmatW_off hx hbS (Ne.symm hbx), gmatW_off haT hbT hab]
          unfold elimW
          push_cast
          ring
      · have hbS : b ∉ S := fun h => hbT (Finset.mem_erase.mpr ⟨hbx, h⟩)
        have hab : a ≠ b := fun e => hbS (e ▸ haS)
        rw [hM, hM₃, gmatW_out (fun h => hbS h.2), gmatW_out (fun h => hbS h.2),
          gmatW_out (fun h => hbT h.2)]
        have hxb : x ≠ b := Ne.symm hbx
        simp [hab, hxb]
    · rw [hout a b haT hax, hM₃, gmatW_out (fun h => haT h.1)]
  have d3 : M₂.det = (p : ℤ) * M₃.det := by
    rw [← det_transpose M₂, ← det_transpose M₃]
    have e : M₂ᵀ = (M₂ᵀ).updateRow x ((p : ℤ) • Pi.single x (1 : ℤ)) := by
      ext i j
      by_cases hi : i = x
      · subst hi
        rw [updateRow_self, transpose_apply, hcolx]
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, Pi.single_apply]
      · rw [updateRow_ne hi]
    rw [e, det_updateRow_smul]
    congr 1
    refine det_eq_of_unit_row x ?_ ?_ ?_
    · intro b
      rw [updateRow_self]
      by_cases hb : b = x
      · subst hb; simp
      · simp [hb, Pi.single_apply]
    · intro b
      rw [transpose_apply, hM₃, gmatW_out (fun h => hxT h.2)]
    · intro a b hb
      by_cases ha : a = x
      · subst ha
        rw [updateRow_self, transpose_apply, hM₃, gmatW_out (fun h => hxT h.2)]
        simp [hb, Pi.single_apply]
      · rw [updateRow_ne ha, transpose_apply, transpose_apply]
        exact hmain b a hb ha
  show (p : ℤ) ^ (S.card - 1) * M.det = (p : ℤ) * M₃.det
  rw [← d1, ← d2, d3]

def tri (w : V → V → ℕ) : List V → List (List ℕ)
  | [] => []
  | x :: rest => rest.map (w x) :: tri w rest

theorem tri_congr {w w' : V → V → ℕ} : ∀ (l : List V), (∀ a ∈ l, ∀ b ∈ l, w a b = w' a b) →
    tri w l = tri w' l
  | [], _ => rfl
  | x :: rest, h => by
    unfold tri
    rw [tri_congr rest (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))]
    congr 1
    exact List.map_congr_left (fun b hb => h x List.mem_cons_self b (List.mem_cons_of_mem _ hb))

theorem sumL_eq : ∀ l : List ℕ, Enum.sumL l = l.sum
  | [] => rfl
  | a :: l => by
    show Nat.add a (Enum.sumL l) = (a :: l).sum
    rw [sumL_eq l, List.sum_cons]; rfl

theorem zipW_map (p ci : ℕ) (f g : V → ℕ) : ∀ l : List V,
    Enum.zipW p ci (l.map f) (l.map g) = l.map (fun b => p * f b + ci * g b)
  | [] => rfl
  | b :: l => by
    show Nat.add (Nat.mul p (f b)) (Nat.mul ci (g b)) :: Enum.zipW p ci (l.map f) (l.map g) = _
    rw [zipW_map p ci f g l]; rfl

theorem elimMu_map (p mu0 : ℕ) (f g : V → ℕ) : ∀ l : List V,
    Enum.elimMu p mu0 (l.map f) (l.map g) = l.map (fun b => p * f b + g b * mu0)
  | [] => rfl
  | b :: l => by
    show Nat.add (Nat.mul p (f b)) (Nat.mul (g b) mu0) :: Enum.elimMu p mu0 (l.map f) (l.map g) = _
    rw [elimMu_map p mu0 f g l]; rfl

theorem elimRows_tri (p : ℕ) (w : V → V → ℕ) (x : V) : ∀ l : List V,
    Enum.elimRows p (l.map (w x)) (tri w l) = tri (fun a b => p * w a b + w x a * w x b) l
  | [] => rfl
  | a :: l => by
    show Enum.zipW p (w x a) (l.map (w a)) (l.map (w x)) ::
      Enum.elimRows p (l.map (w x)) (tri w l) = _
    rw [elimRows_tri p w x l, zipW_map]
    rfl

theorem detQ_spec : ∀ (fuel : ℕ) (vs : List V) (μ : V → ℕ) (w : V → V → ℕ), vs.Nodup → vs ≠ [] →
    vs.length ≤ fuel → (∀ a ∈ vs, ∀ b ∈ vs, w a b = w b a) →
    0 < (Enum.detQ fuel (vs.map μ) (tri w vs)).2 ∧
    detW μ w vs.toFinset * ((Enum.detQ fuel (vs.map μ) (tri w vs)).2 : ℤ) =
      ((Enum.detQ fuel (vs.map μ) (tri w vs)).1 : ℤ) := by
  intro fuel
  induction fuel with
  | zero =>
    intro vs μ w _ hne hlen _
    cases vs with
    | nil => exact absurd rfl hne
    | cons x rest => simp at hlen
  | succ fuel ih =>
    intro vs μ w hnd hne hlen hsym
    cases vs with
    | nil => exact absurd rfl hne
    | cons x rest =>
      have hxr : x ∉ rest := (List.nodup_cons.mp hnd).1
      have hndr : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hS : (x :: rest).toFinset.erase x = rest.toFinset := by
        rw [List.toFinset_cons, Finset.erase_insert]
        simpa using hxr
      have hxS : x ∈ (x :: rest).toFinset := by simp
      have hcard : (x :: rest).toFinset.card = rest.length + 1 := by
        rw [List.toFinset_card_of_nodup hnd]; rfl
      have hpiv : pivot μ w (x :: rest).toFinset x = μ x + Enum.sumL (rest.map (w x)) := by
        unfold pivot
        rw [hS, sumL_eq, List.sum_toFinset _ hndr]
      generalize hp : μ x + Enum.sumL (rest.map (w x)) = p at hpiv
      have hunf : Enum.detQ (fuel + 1) ((x :: rest).map μ) (tri w (x :: rest)) =
          bif Nat.beq p 0 then (0, 1) else
          match rest.map μ with
          | [] => (μ x, 1)
          | _ :: _ =>
            ((Enum.detQ fuel (Enum.elimMu p (μ x) (rest.map μ) (rest.map (w x)))
                (Enum.elimRows p (rest.map (w x)) (tri w rest))).1,
             Nat.mul (Enum.detQ fuel (Enum.elimMu p (μ x) (rest.map μ) (rest.map (w x)))
                (Enum.elimRows p (rest.map (w x)) (tri w rest))).2
               (Nat.pow p (Nat.sub (rest.map μ).length 1))) := by
        rw [← hp]; rfl
      rw [hunf]
      cases hb : Nat.beq p 0 with
      | true =>
        have hp0 : p = 0 := Nat.eq_of_beq_eq_true hb
        simp only [cond_true]
        refine ⟨Nat.one_pos, ?_⟩
        rw [detW_eq_zero_of_pivot hxS (by rw [hpiv, hp0])]
        simp
      | false =>
        have hp0 : p ≠ 0 := Nat.ne_of_beq_eq_false hb
        have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp0
        simp only [cond_false]
        have helim := detW_elim (μ := μ) (w := w) hxS
        rw [hpiv, hS, hcard, Nat.add_sub_cancel] at helim
        cases rest with
        | nil =>
          simp only [List.map_nil]
          refine ⟨Nat.one_pos, ?_⟩
          have hd : detW μ w [x].toFinset = (p : ℤ) := by
            simpa [detW_empty] using helim
          have hpx : p = μ x := by rw [← hp]; simp [Enum.sumL]
          rw [hd, hpx]; simp
        | cons y rest' =>
          simp only [List.map_cons]
          have hrest : (y :: rest') ≠ [] := by simp
          have hlen' : (y :: rest').length ≤ fuel := by
            simp only [List.length_cons] at hlen ⊢; omega
          have hsymx : ∀ a ∈ (y :: rest'), w x a = w a x := fun a ha =>
            hsym x List.mem_cons_self a (List.mem_cons_of_mem _ ha)
          have e1 : Enum.elimMu p (μ x) ((y :: rest').map μ) ((y :: rest').map (w x)) =
              (y :: rest').map (elimMuF p μ w x) := by
            rw [elimMu_map]
            refine List.map_congr_left ?_
            intro a ha
            unfold elimMuF
            rw [hsymx a ha]
          have e2 : Enum.elimRows p ((y :: rest').map (w x)) (tri w (y :: rest')) =
              tri (elimW p w x) (y :: rest') := by
            rw [elimRows_tri]
            refine tri_congr _ ?_
            intro a ha b _
            unfold elimW
            rw [hsymx a ha]
          have hsym' : ∀ a ∈ (y :: rest'), ∀ b ∈ (y :: rest'), elimW p w x a b = elimW p w x b a := by
            intro a ha b hb
            unfold elimW
            rw [hsym a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb),
              hsymx a ha, hsymx b hb]
            ring
          have hIH := ih (y :: rest') (elimMuF p μ w x) (elimW p w x) hndr hrest hlen' hsym'
          simp only [List.map_cons] at e1 e2 hIH
          rw [e1, e2]
          obtain ⟨hpos, hval⟩ := hIH
          refine ⟨Nat.mul_pos hpos (Nat.pow_pos (Nat.pos_of_ne_zero hp0)), ?_⟩
          have hlen2 : (List.length (μ y :: List.map μ rest')).sub 1 = rest'.length := by
            show (List.map μ rest').length + 1 - 1 = rest'.length
            simp
          have hk : (y :: rest').length = rest'.length + 1 := rfl
          rw [hk, pow_succ] at helim
          have hcancel : (p : ℤ) ^ rest'.length * detW μ w (x :: y :: rest').toFinset =
              detW (elimMuF p μ w x) (elimW p w x) (y :: rest').toFinset := by
            have : (p : ℤ) * ((p : ℤ) ^ rest'.length * detW μ w (x :: y :: rest').toFinset) =
                (p : ℤ) * detW (elimMuF p μ w x) (elimW p w x) (y :: rest').toFinset := by
              rw [← helim]; ring
            exact mul_left_cancel₀ hpZ this
          rw [hlen2]
          show detW μ w (x :: y :: rest').toFinset * ((_ * p ^ rest'.length : ℕ) : ℤ) = _
          rw [← hval, ← hcancel]
          push_cast
          ring

end A340708F

namespace A340708F

open Matrix Finset OMA.S_oeis_a340708

section General

variable {V : Type*} [Fintype V] [DecidableEq V]

end General

section Circuit

variable {n : ℕ}

end Circuit

end A340708F

namespace A340708F.Enum

theorem nb_eq (c k : ℕ) : nb c k = c / 2 ^ k % 2 := by
  show (c >>> k) % 2 = _
  rw [Nat.shiftRight_eq_div_pow]

theorem nb_le (c k : ℕ) : nb c k ≤ 1 := by
  rw [nb_eq]; omega

theorem testBit_eq (c k : ℕ) : c.testBit k = decide (nb c k = 1) := by
  rw [nb_eq]; exact Nat.testBit_eq_decide_div_mod_eq

theorem blt_true {a b : ℕ} (h : a < b) : Nat.blt a b = true := by
  rw [Nat.blt_eq]; exact h

theorem blt_false {a b : ℕ} (h : ¬a < b) : Nat.blt a b = false := by
  rw [← Bool.not_eq_true, Nat.blt_eq]; exact h

theorem lt_of_blt {a b : ℕ} (h : Nat.blt a b = true) : a < b := by
  rwa [Nat.blt_eq] at h

def Pre (C : Cls) (p b c : ℕ) : Prop := p ≤ C.P ∧ c >>> (C.P - p) = b

theorem pb_full (C : Cls) (c q : ℕ) : pb C.P c q = nb c (C.P - 1 - q) := rfl

theorem pb_pre {C : Cls} {p b c q : ℕ} (h : Pre C p b c) (hq : q < p) :
    pb p b q = nb c (C.P - 1 - q) := by
  obtain ⟨hp, hb⟩ := h
  show nb b (p - 1 - q) = _
  rw [← hb]
  show ((c >>> (C.P - p)) >>> (p - 1 - q)) % 2 = (c >>> (C.P - 1 - q)) % 2
  rw [← Nat.shiftRight_add]
  congr 2
  omega

theorem ones_cons (p b q : ℕ) (qs : List ℕ) :
    ones p b (q :: qs) = if q < p then pb p b q + ones p b qs else ones p b qs := by
  show (bif Nat.blt q p then Nat.add (pb p b q) (ones p b qs) else ones p b qs) = _
  by_cases h : q < p
  · rw [blt_true h, if_pos h]; rfl
  · rw [blt_false h, if_neg h]; rfl

theorem decd_cons (p q : ℕ) (qs : List ℕ) :
    decd p (q :: qs) = if q < p then decd p qs + 1 else decd p qs := by
  show (bif Nat.blt q p then Nat.add (decd p qs) 1 else decd p qs) = _
  by_cases h : q < p
  · rw [blt_true h, if_pos h]; rfl
  · rw [blt_false h, if_neg h]; rfl

theorem pb_le (p b q : ℕ) : pb p b q ≤ 1 := nb_le _ _

theorem ones_le {C : Cls} {p b c : ℕ} (h : Pre C p b c) : ∀ L : List ℕ, ones p b L ≤ ones C.P c L
  | [] => le_rfl
  | q :: qs => by
    rw [ones_cons, ones_cons]
    have ih := ones_le h qs
    by_cases hq : q < p
    · have hqP : q < C.P := lt_of_lt_of_le hq h.1
      rw [if_pos hq, if_pos hqP, pb_pre h hq, pb_full]
      omega
    · rw [if_neg hq]
      split_ifs <;> omega

theorem decd_le {C : Cls} {p b c : ℕ} (h : Pre C p b c) :
    ∀ L : List ℕ, decd p L + ones C.P c L ≤ L.length + ones p b L
  | [] => le_rfl
  | q :: qs => by
    rw [ones_cons, ones_cons, decd_cons]
    have ih := decd_le h qs
    by_cases hq : q < p
    · have hqP : q < C.P := lt_of_lt_of_le hq h.1
      rw [if_pos hq, if_pos hq, if_pos hqP, pb_pre h hq, pb_full]
      simp only [List.length_cons]
      omega
    · rw [if_neg hq, if_neg hq]
      have := pb_le C.P c q
      simp only [List.length_cons]
      split_ifs <;> omega

structure WF (C : Cls) : Prop where
  vgt : 1 < C.v
  vlt : C.v < 16
  plen : C.pairs.length = C.P
  dlen : C.degs.length = C.v
  ilen : C.inc.length = C.v
  posOK : ∀ i j, i < j → j < C.v →
    pos C.v i j < C.P ∧ C.pairs.getD (pos C.v i j) (0, 0) = (i, j)
  pairOK : ∀ q, q < C.P → (C.pairs.getD q (0, 0)).1 < (C.pairs.getD q (0, 0)).2 ∧
    (C.pairs.getD q (0, 0)).2 < C.v ∧
    pos C.v (C.pairs.getD q (0, 0)).1 (C.pairs.getD q (0, 0)).2 = q
  incOK : ∀ i, i < C.v → C.inc.getD i [] =
    ((List.range C.v).filter (fun j => !(Nat.beq j i))).map (fun j => upos C.v i j)

theorem WF.of_wf {C : Cls} (h : wf C = true) : WF C := by
  unfold wf at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨lt_of_blt h1, lt_of_blt h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4,
    Nat.eq_of_beq_eq_true h5, ?_, ?_, ?_⟩
  · intro i j hij hj
    have := h6 i (lt_trans hij hj) j hj
    rw [blt_true hij] at this
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
    obtain ⟨⟨a, b⟩, c⟩ := this
    refine ⟨lt_of_blt a, ?_⟩
    exact Prod.ext (Nat.eq_of_beq_eq_true b) (Nat.eq_of_beq_eq_true c)
  · intro q hq
    obtain ⟨⟨a, b⟩, c⟩ := h7 q hq
    exact ⟨lt_of_blt a, lt_of_blt b, Nat.eq_of_beq_eq_true c⟩
  · intro i hi
    have := h8 i hi
    simpa using this

theorem getD_nil_of_le {α : Type} {l : List α} {i : ℕ} {d : α} (h : l.length ≤ i) :
    l.getD i d = d := by
  simp [List.getD, List.getElem?_eq_none h]

theorem inc_len {C : Cls} (hwf : WF C) {i : ℕ} (hi : i < C.v) :
    (C.inc.getD i []).length ≤ C.v - 1 := by
  rw [hwf.incOK i hi, List.length_map]
  have : ((List.range C.v).filter (fun j => !(Nat.beq j i))).length < (List.range C.v).length := by
    rw [List.length_filter_lt_length_iff_exists]
    refine ⟨i, List.mem_range.mpr hi, ?_⟩
    simp
  rw [List.length_range] at this
  omega

theorem inc_lt {C : Cls} (hwf : WF C) {i : ℕ} (hi : i < C.v) :
    ∀ q ∈ C.inc.getD i [], q < C.P := by
  intro q hq
  rw [hwf.incOK i hi, List.mem_map] at hq
  obtain ⟨j, hj, rfl⟩ := hq
  rw [List.mem_filter, List.mem_range] at hj
  obtain ⟨hjv, hne⟩ := hj
  have hji : j ≠ i := by
    intro e; subst e; simp at hne
  unfold upos
  by_cases h : i < j
  · rw [blt_true h]; exact (hwf.posOK i j h hjv).1
  · rw [blt_false h]
    have : j < i := by omega
    exact (hwf.posOK j i this hi).1

def BadDeg (C : Cls) (c : ℕ) : Prop :=
  ∃ i, i < C.v ∧ ones C.P c (C.inc.getD i []) ≠ C.degs.getD i 0

theorem over_bad {C : Cls} (hwf : WF C) {p b c i : ℕ} (h : Pre C p b c) (ho : ovr C p b i = true) :
    i < C.v ∧ ones C.P c (C.inc.getD i []) ≠ C.degs.getD i 0 := by
  have hi : i < C.v := by
    by_contra hcon
    have hcon' : C.v ≤ i := not_lt.mp hcon
    have e1 : C.inc.getD i [] = [] := getD_nil_of_le (by rw [hwf.ilen]; exact hcon')
    have e2 : C.degs.getD i 0 = 0 := getD_nil_of_le (by rw [hwf.dlen]; exact hcon')
    unfold ovr at ho
    rw [e1, e2] at ho
    simp [ones, decd] at ho
  refine ⟨hi, ?_⟩
  have h1 := ones_le h (C.inc.getD i [])
  have h2 := decd_le h (C.inc.getD i [])
  have h3 := inc_len hwf hi
  unfold ovr at ho
  rw [Bool.or_eq_true] at ho
  rcases ho with ho | ho
  · have := lt_of_blt ho
    omega
  · have := lt_of_blt ho
    change C.v - 1 - C.degs.getD i 0 <
      decd p (C.inc.getD i []) - ones p b (C.inc.getD i []) at this
    omega

def spos (C : Cls) (s k : ℕ) : ℕ :=
  upos C.v (sg s (C.pairs.getD k (0, 0)).1) (sg s (C.pairs.getD k (0, 0)).2)

theorem walk_cons (v s p b i j : ℕ) (rest : List (ℕ × ℕ)) (q : ℕ) :
    walk v s p b ((i, j) :: rest) q =
      (bif Nat.blt q p then
        bif Nat.blt (upos v (sg s i) (sg s j)) p then
          bif Nat.beq (pb p b q) (pb p b (upos v (sg s i) (sg s j))) then
            walk v s p b rest (Nat.add q 1)
          else Nat.beq (pb p b q) 1
        else false
      else false) := rfl

theorem walk_spec {C : Cls} {s p b c : ℕ} (h : Pre C p b c) :
    ∀ (rest : List (ℕ × ℕ)) (q : ℕ), walk C.v s p b rest q = true →
      ∃ k, k < rest.length ∧ q + k < p ∧
        (∀ k', k' < k → nb c (C.P - 1 - (q + k')) =
          nb c (C.P - 1 - upos C.v (sg s (rest.getD k' (0, 0)).1) (sg s (rest.getD k' (0, 0)).2))) ∧
        nb c (C.P - 1 - (q + k)) = 1 ∧
        nb c (C.P - 1 - upos C.v (sg s (rest.getD k (0, 0)).1) (sg s (rest.getD k (0, 0)).2)) = 0
  | [], q, hw => by cases hw
  | (i, j) :: rest, q, hw => by
    rw [walk_cons] at hw
    cases h1 : Nat.blt q p with
    | false => rw [h1] at hw; cases hw
    | true =>
      rw [h1] at hw
      simp only [cond_true] at hw
      have hq : q < p := lt_of_blt h1
      cases h2 : Nat.blt (upos C.v (sg s i) (sg s j)) p with
      | false => rw [h2] at hw; cases hw
      | true =>
        rw [h2] at hw
        simp only [cond_true] at hw
        have hu : upos C.v (sg s i) (sg s j) < p := lt_of_blt h2
        rw [pb_pre h hq, pb_pre h hu] at hw
        cases h3 : Nat.beq (nb c (C.P - 1 - q)) (nb c (C.P - 1 - upos C.v (sg s i) (sg s j))) with
        | true =>
          rw [h3] at hw
          simp only [cond_true] at hw
          have heq := Nat.eq_of_beq_eq_true h3
          obtain ⟨k, hk1, hk2, hk3, hk4, hk5⟩ := walk_spec h rest (q + 1) hw
          refine ⟨k + 1, by simp only [List.length_cons]; omega, by omega, ?_, ?_, ?_⟩
          · intro k' hk'
            cases k' with
            | zero => simpa using heq
            | succ k'' =>
              have := hk3 k'' (by omega)
              rw [List.getD_cons_succ]
              rw [show q + (k'' + 1) = q + 1 + k'' by omega]
              exact this
          · rw [show q + (k + 1) = q + 1 + k by omega]; exact hk4
          · rw [List.getD_cons_succ]; exact hk5
        | false =>
          rw [h3] at hw
          simp only [cond_false] at hw
          have hx : nb c (C.P - 1 - q) = 1 := Nat.eq_of_beq_eq_true hw
          have hne := Nat.ne_of_beq_eq_false h3
          have hy := nb_le c (C.P - 1 - upos C.v (sg s i) (sg s j))
          refine ⟨0, by simp, by omega, ?_, ?_, ?_⟩
          · intro k' hk'; omega
          · simpa using hx
          · simp only [List.getD_cons_zero]
            omega

def SymLt (C : Cls) (c : ℕ) : Prop :=
  ∃ s, permOK C s = true ∧ ∃ k, k < C.P ∧
    (∀ k', k' < k → nb c (C.P - 1 - k') = nb c (C.P - 1 - spos C s k')) ∧
    nb c (C.P - 1 - k) = 1 ∧ nb c (C.P - 1 - spos C s k) = 0

theorem sym_lt {C : Cls} (hwf : WF C) {s p b c : ℕ} (h : Pre C p b c)
    (hs : symCheck C s p b = true) : SymLt C c := by
  unfold symCheck at hs
  rw [Bool.and_eq_true] at hs
  obtain ⟨hperm, hwalk⟩ := hs
  obtain ⟨k, hk1, hk2, hk3, hk4, hk5⟩ := walk_spec h C.pairs 0 hwalk
  refine ⟨s, hperm, k, by rw [← hwf.plen]; exact hk1, ?_, ?_, ?_⟩
  · intro k' hk'
    have := hk3 k' hk'
    simpa [spos] using this
  · simpa using hk4
  · exact hk5

def Closed (C : Cls) (B : ℕ) (exc : List ℕ) (c : ℕ) : Prop :=
  BadDeg C c ∨ SymLt C c ∨ leafCheck C B exc c = true

def RootOK (C : Cls) (B : ℕ) (exc : List ℕ) (r : ℕ × ℕ × ℕ × ℕ) : Prop :=
  ∃ certs certs', visit C B exc (C.pairs.drop r.1) r.1 r.2.1 r.2.2.1 r.2.2.2 certs = some certs'

def RootsOK (C : Cls) (B : ℕ) (exc : List ℕ) (l : List (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  ∀ r ∈ l, RootOK C B exc r

theorem RootsOK.append {C : Cls} {B : ℕ} {exc : List ℕ} {l1 l2 : List (ℕ × ℕ × ℕ × ℕ)}
    (h1 : RootsOK C B exc l1) (h2 : RootsOK C B exc l2) : RootsOK C B exc (l1 ++ l2) := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact h1 r h
  · exact h2 r h

end A340708F.Enum

namespace A340708F

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Enum

structure Lab (C : Cls) (w : V → V → ℕ) (A : Finset V) (e : ℕ → V) : Prop where
  inj : ∀ i, i < C.v → ∀ j, j < C.v → e i = e j → i = j
  mem : ∀ x, x ∈ A ↔ ∃ i, i < C.v ∧ e i = x
  deg : ∀ i, i < C.v → deg w A (e i) = C.degs.getD i 0

def IsCode (C : Cls) (w : V → V → ℕ) (e : ℕ → V) (c : ℕ) : Prop :=
  c < 2 ^ C.P ∧ ∀ i j, i < j → j < C.v → nb c (C.P - 1 - pos C.v i j) = w (e i) (e j)

theorem nbeq_iff (j i : ℕ) : (!(Nat.beq j i)) = true ↔ j ≠ i := by
  cases h : Nat.beq j i with
  | true => simp [Nat.eq_of_beq_eq_true h]
  | false => simp [Nat.ne_of_beq_eq_false h]

theorem code_upos {C : Cls} {w : V → V → ℕ} {e : ℕ → V} {c : ℕ} (hw : Symm w)
    (hc : IsCode C w e c) {i j : ℕ} (hi : i < C.v) (hj : j < C.v) (hij : i ≠ j) :
    nb c (C.P - 1 - upos C.v i j) = w (e i) (e j) := by
  unfold upos
  by_cases h : i < j
  · rw [blt_true h]; exact hc.2 i j h hj
  · rw [blt_false h]
    have h' : j < i := by omega
    rw [hw (e i) (e j)]
    exact hc.2 j i h' hi

theorem Lab.memA {C : Cls} {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} (hl : Lab C w A e) {i : ℕ}
    (hi : i < C.v) : e i ∈ A := (hl.mem _).mpr ⟨i, hi, rfl⟩

theorem erase_eq {C : Cls} {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} (hl : Lab C w A e) {i : ℕ}
    (hi : i < C.v) :
    A.erase (e i) = (((List.range C.v).filter (fun j => !(Nat.beq j i))).map e).toFinset := by
  ext x
  simp only [Finset.mem_erase, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
    nbeq_iff, hl.mem]
  constructor
  · rintro ⟨hne, k, hk, rfl⟩
    exact ⟨k, ⟨hk, fun h => hne (by rw [h])⟩, rfl⟩
  · rintro ⟨j, ⟨hj, hji⟩, rfl⟩
    exact ⟨fun h => hji (hl.inj j hj i hi h), j, hj, rfl⟩

theorem nodup_others {C : Cls} {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} (hl : Lab C w A e)
    (i : ℕ) : (((List.range C.v).filter (fun j => !(Nat.beq j i))).map e).Nodup := by
  refine List.Nodup.map_on ?_ (List.nodup_range.filter _)
  intro x hx y hy hxy
  rw [List.mem_filter, List.mem_range] at hx hy
  exact hl.inj x hx.1 y hy.1 hxy

theorem ones_full (C : Cls) (c : ℕ) : ∀ L : List ℕ, (∀ q ∈ L, q < C.P) →
    ones C.P c L = (L.map (fun q => nb c (C.P - 1 - q))).sum
  | [], _ => rfl
  | q :: qs, h => by
    rw [ones_cons, if_pos (h q List.mem_cons_self), pb_full,
      ones_full C c qs (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))]
    simp

theorem deg_code {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} {c : ℕ}
    (hw : Symm w) (hl : Lab C w A e) (hc : IsCode C w e c) {i : ℕ} (hi : i < C.v) :
    deg w A (e i) = ones C.P c (C.inc.getD i []) := by
  rw [ones_full C c _ (inc_lt hwf hi), hwf.incOK i hi]
  unfold deg
  rw [erase_eq hl hi, List.sum_toFinset _ (nodup_others hl i), List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left ?_
  intro j hj
  rw [List.mem_filter, List.mem_range, nbeq_iff] at hj
  simp only [Function.comp]
  exact (code_upos hw hc hi hj.1 (Ne.symm hj.2)).symm

theorem not_bad {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} {c : ℕ}
    (hw : Symm w) (hl : Lab C w A e) (hc : IsCode C w e c) : ¬BadDeg C c := by
  rintro ⟨i, hi, hne⟩
  exact hne (by rw [← deg_code hwf hw hl hc hi, hl.deg i hi])

theorem exists_bits : ∀ (P : ℕ) (β : ℕ → ℕ), (∀ q, q < P → β q ≤ 1) →
    ∃ c, c < 2 ^ P ∧ ∀ q, q < P → nb c (P - 1 - q) = β q := by
  intro P
  induction P with
  | zero => intro β _; exact ⟨0, by simp, fun q hq => absurd hq (Nat.not_lt_zero _)⟩
  | succ P ih =>
    intro β hβ
    obtain ⟨c0, hc0, hb⟩ := ih β (fun q hq => hβ q (by omega))
    have hP := hβ P (by omega)
    refine ⟨2 * c0 + β P, by rw [pow_succ]; omega, ?_⟩
    intro q hq
    by_cases hqP : q = P
    · subst hqP
      rw [show q + 1 - 1 - q = 0 by omega, nb_eq]
      simp only [pow_zero, Nat.div_one]
      omega
    · have hq' : q < P := by omega
      rw [show P + 1 - 1 - q = 1 + (P - 1 - q) by omega]
      show ((2 * c0 + β P) >>> (1 + (P - 1 - q))) % 2 = β q
      rw [Nat.shiftRight_add]
      have : (2 * c0 + β P) >>> 1 = c0 := by
        rw [Nat.shiftRight_eq_div_pow]; omega
      rw [this]
      exact hb q hq'

theorem exists_code {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V} {e : ℕ → V}
    (hs : Simple w A) (hl : Lab C w A e) : ∃ c, IsCode C w e c := by
  obtain ⟨c, hc, hb⟩ := exists_bits C.P
    (fun q => w (e (C.pairs.getD q (0, 0)).1) (e (C.pairs.getD q (0, 0)).2)) (by
      intro q hq
      obtain ⟨h1, h2, _⟩ := hwf.pairOK q hq
      refine hs _ (hl.memA (lt_trans h1 h2)) _ (hl.memA h2) ?_
      intro h
      have := hl.inj _ (lt_trans h1 h2) _ h2 h
      omega)
  refine ⟨c, hc, ?_⟩
  intro i j hij hj
  obtain ⟨h1, h2⟩ := hwf.posOK i j hij hj
  rw [hb _ h1, h2]

theorem perm_facts {C : Cls} {s : ℕ} (h : permOK C s = true) :
    (∀ i, i < C.v → sg s i < C.v ∧ C.degs.getD (sg s i) 0 = C.degs.getD i 0) ∧
    (∀ i, i < C.v → ∀ j, j < C.v → sg s i = sg s j → i = j) := by
  unfold permOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun i hi => ⟨lt_of_blt (h1 i hi).1, Nat.eq_of_beq_eq_true (h1 i hi).2⟩, ?_⟩
  intro i hi j hj hij
  rcases h2 i hi j hj with h | h
  · exact Nat.eq_of_beq_eq_true h
  · rw [hij] at h
    have : Nat.beq (sg s j) (sg s j) = true := by simp
    rw [this] at h
    simp at h

theorem lab_perm {C : Cls} {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} {s : ℕ}
    (hl : Lab C w A e) (hp : permOK C s = true) : Lab C w A (fun i => e (sg s i)) := by
  obtain ⟨p1, p2⟩ := perm_facts hp
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj h
    exact p2 i hi j hj (hl.inj _ (p1 i hi).1 _ (p1 j hj).1 h)
  · intro x
    rw [hl.mem]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have himg : (Finset.range C.v).image (sg s) = Finset.range C.v := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro y hy
          rw [Finset.mem_image] at hy
          obtain ⟨i, hi, rfl⟩ := hy
          exact Finset.mem_range.mpr (p1 i (Finset.mem_range.mp hi)).1
        · rw [Finset.card_image_of_injOn]
          intro a ha b hb hab
          exact p2 a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) hab
      have hk' : k ∈ (Finset.range C.v).image (sg s) := by
        rw [himg]; exact Finset.mem_range.mpr hk
      rw [Finset.mem_image] at hk'
      obtain ⟨i, hi, hik⟩ := hk'
      exact ⟨i, Finset.mem_range.mp hi, by rw [hik]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨sg s i, (p1 i hi).1, rfl⟩
  · intro i hi
    rw [hl.deg _ (p1 i hi).1, (p1 i hi).2]

theorem code_perm {C : Cls} (hwf : WF C) {w : V → V → ℕ} {e : ℕ → V} {s c c' : ℕ} (hw : Symm w)
    (hp : permOK C s = true) (hc : IsCode C w e c) (hc' : IsCode C w (fun i => e (sg s i)) c')
    {k : ℕ} (hk : k < C.P) : nb c' (C.P - 1 - k) = nb c (C.P - 1 - spos C s k) := by
  obtain ⟨p1, p2⟩ := perm_facts hp
  obtain ⟨h1, h2, h3⟩ := hwf.pairOK k hk
  have hi : (C.pairs.getD k (0, 0)).1 < C.v := lt_trans h1 h2
  have := hc'.2 _ _ h1 h2
  rw [h3] at this
  rw [this]
  unfold spos
  rw [code_upos hw hc (p1 _ hi).1 (p1 _ h2).1]
  intro h
  have := p2 _ hi _ h2 h
  omega

theorem lt_of_symLt {C : Cls} (hwf : WF C) {w : V → V → ℕ} {e : ℕ → V} {s c c' : ℕ} (hw : Symm w)
    (hp : permOK C s = true) (hc : IsCode C w e c) (hc' : IsCode C w (fun i => e (sg s i)) c')
    {k : ℕ} (hk : k < C.P)
    (h1 : ∀ k', k' < k → nb c (C.P - 1 - k') = nb c (C.P - 1 - spos C s k'))
    (h2 : nb c (C.P - 1 - k) = 1) (h3 : nb c (C.P - 1 - spos C s k) = 0) : c' < c := by
  refine Nat.lt_of_testBit (C.P - 1 - k) ?_ ?_ ?_
  · rw [testBit_eq, code_perm hwf hw hp hc hc' hk, h3]; rfl
  · rw [testBit_eq, h2]; rfl
  · intro j hj
    by_cases hjP : j < C.P
    · have hk' : C.P - 1 - j < k := by omega
      have e1 := code_perm hwf hw hp hc hc' (k := C.P - 1 - j) (by omega)
      have e2 := h1 (C.P - 1 - j) hk'
      rw [show C.P - 1 - (C.P - 1 - j) = j by omega] at e1 e2
      rw [testBit_eq, testBit_eq, e1, ← e2]
    · have hP : 2 ^ C.P ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hc'.1 hP),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hc.1 hP)]

theorem class_closed {C : Cls} (hwf : WF C) {B : ℕ} {exc : List ℕ}
    (hall : ∀ c, c < 2 ^ C.P → Closed C B exc c) {w : V → V → ℕ} {A : Finset V} (hw : Symm w)
    (hs : Simple w A) : ∀ (c : ℕ) (e : ℕ → V), Lab C w A e → IsCode C w e c →
      ∃ e' c', Lab C w A e' ∧ IsCode C w e' c' ∧ leafCheck C B exc c' = true := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro e hl hc
    rcases hall c hc.1 with hbad | hsym | hleaf
    · exact absurd hbad (not_bad hwf hw hl hc)
    · obtain ⟨s, hp, k, hk, h1, h2, h3⟩ := hsym
      have hl' := lab_perm hl hp
      obtain ⟨c', hc'⟩ := exists_code hwf hs hl'
      exact ih c' (lt_of_symLt hwf hw hp hc hc' hk h1 h2 h3) _ hl' hc'
    · exact ⟨e, c, hl, hc, hleaf⟩

theorem tri_range' (w : V → V → ℕ) (e : ℕ → V) : ∀ (n k : ℕ),
    tri w ((List.range' k n).map e) =
      (List.range' k n).map (fun i => (List.range' (i + 1) (k + n - 1 - i)).map (fun j => w (e i) (e j)))
  | 0, k => rfl
  | n + 1, k => by
    rw [List.range'_succ, List.map_cons, List.map_cons]
    show ((List.range' (k + 1) n).map e).map (w (e k)) :: tri w ((List.range' (k + 1) n).map e) = _
    rw [tri_range' w e n (k + 1), List.map_map]
    congr 1
    · rw [show k + (n + 1) - 1 - k = n by omega]; rfl
    · refine List.map_congr_left ?_
      intro i _
      rw [show k + 1 + n - 1 - i = k + (n + 1) - 1 - i by omega]

theorem rowsOf_eq {C : Cls} {w : V → V → ℕ} {e : ℕ → V} {c : ℕ} (hc : IsCode C w e c) :
    rowsOf C.v C.P c = tri w ((List.range' 0 C.v).map e) := by
  rw [tri_range', rowsOf, List.range_eq_range']
  refine List.map_congr_left ?_
  intro i hi
  have hiv : i < C.v := by
    have := List.mem_range'_1.mp hi; omega
  unfold rowOf
  rw [show 0 + C.v - 1 - i = C.v - 1 - i by omega]
  refine List.map_congr_left ?_
  intro j hj
  have hj' := List.mem_range'_1.mp hj
  exact hc.2 i j (by omega) (by omega)

theorem tauLe_sound {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} {c B : ℕ}
    (hw : Symm w) (hl : Lab C w A e) (hc : IsCode C w e c) (ht : tauLe C B c = true) :
    tau w A (e 0) ≤ (B : ℤ) := by
  have hv := hwf.vgt
  have h0 : e 0 ∈ A := hl.memA (by omega)
  set rest := (List.range' 1 (C.v - 1)).map e with hrest
  have hrange : List.range' 0 C.v = 0 :: List.range' 1 (C.v - 1) := by
    have : C.v = (C.v - 1) + 1 := by omega
    rw [this, List.range'_succ]; simp
  have hrows : rowsOf C.v C.P c = rest.map (fun a => w a (e 0)) :: tri w rest := by
    rw [rowsOf_eq hc, hrange, List.map_cons]
    show rest.map (w (e 0)) :: tri w rest = _
    congr 1
    refine List.map_congr_left ?_
    intro a _
    exact hw (e 0) a
  have hmem : ∀ x, x ∈ rest ↔ ∃ j, 1 ≤ j ∧ j < C.v ∧ e j = x := by
    intro x
    rw [hrest, List.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have := List.mem_range'_1.mp hj
      exact ⟨j, by omega, by omega, rfl⟩
    · rintro ⟨j, h1, h2, rfl⟩
      exact ⟨j, List.mem_range'_1.mpr (by omega), rfl⟩
  have hnd : rest.Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range'
    intro x hx y hy hxy
    have hx' := List.mem_range'_1.mp hx
    have hy' := List.mem_range'_1.mp hy
    exact hl.inj x (by omega) y (by omega) hxy
  have hne : rest ≠ [] := by
    intro h
    have : rest.length = 0 := by rw [h]; rfl
    rw [hrest, List.length_map, List.length_range'] at this
    omega
  have hlen : rest.length ≤ C.v := by
    rw [hrest, List.length_map, List.length_range']; omega
  have hfin : rest.toFinset = A.erase (e 0) := by
    ext x
    rw [List.mem_toFinset, hmem, Finset.mem_erase, hl.mem]
    constructor
    · rintro ⟨j, h1, h2, rfl⟩
      refine ⟨fun h => ?_, j, h2, rfl⟩
      have := hl.inj j h2 0 (by omega) h
      omega
    · rintro ⟨hne0, j, hj, rfl⟩
      refine ⟨j, ?_, hj, rfl⟩
      by_contra hcon
      have : j = 0 := by omega
      exact hne0 (by rw [this])
  have hspec := detQ_spec C.v rest (fun a => w a (e 0)) w hnd hne hlen
    (fun a _ b _ => hw a b)
  unfold tauLe at ht
  rw [hrows] at ht
  simp only [Bool.and_eq_true] at ht
  obtain ⟨_, hle⟩ := ht
  have hle' : (detQ C.v (rest.map (fun a => w a (e 0))) (tri w rest)).1 ≤
      B * (detQ C.v (rest.map (fun a => w a (e 0))) (tri w rest)).2 := Nat.le_of_ble_eq_true hle
  obtain ⟨hpos, hval⟩ := hspec
  rw [tau_eq_detW h0, ← hfin]
  have hposZ : (0 : ℤ) < ((detQ C.v (rest.map (fun a => w a (e 0))) (tri w rest)).2 : ℤ) := by
    exact_mod_cast hpos
  have hleZ : ((detQ C.v (rest.map (fun a => w a (e 0))) (tri w rest)).1 : ℤ) ≤
      (B : ℤ) * ((detQ C.v (rest.map (fun a => w a (e 0))) (tri w rest)).2 : ℤ) := by
    exact_mod_cast hle'
  rw [← hval] at hleZ
  exact le_of_mul_le_mul_right hleZ hposZ

theorem exists_perm_map {α β : Type*} [DecidableEq α] (g : α → β) :
    ∀ (l₂ : List β) (l : List α), (l.map g).Perm l₂ → ∃ l' : List α, l'.Perm l ∧ l'.map g = l₂
  | [], l, h => by
    have h1 := h.length_eq
    simp only [List.length_map, List.length_nil] at h1
    have : l = [] := List.eq_nil_of_length_eq_zero h1
    exact ⟨[], by rw [this], rfl⟩
  | x :: l₂, l, h => by
    have hx : x ∈ l.map g := h.symm.subset List.mem_cons_self
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have h1 : l.Perm (a :: l.erase a) := List.perm_cons_erase ha
    have h2 : ((l.erase a).map g).Perm l₂ := by
      have h3 : (g a :: (l.erase a).map g).Perm (g a :: l₂) := (h1.map g).symm.trans h
      exact List.Perm.cons_inv h3
    obtain ⟨l'', hp, hm⟩ := exists_perm_map g l₂ (l.erase a) h2
    exact ⟨a :: l'', (hp.cons a).trans h1.symm, by rw [List.map_cons, hm]⟩

theorem exists_lab {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V}
    (hd : degs w A = (C.degs : Multiset ℕ)) : ∃ e, Lab C w A e := by
  have hperm : (A.toList.map (deg w A)).Perm C.degs := by
    rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, Finset.coe_toList]
    exact hd
  obtain ⟨l, hlp, hlm⟩ := exists_perm_map (deg w A) C.degs A.toList hperm
  have hlen : l.length = C.v := by
    rw [← hwf.dlen, ← hlm, List.length_map]
  have hnd : l.Nodup := hlp.nodup_iff.mpr A.nodup_toList
  have hne : l ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen; have := hwf.vgt; omega
  obtain ⟨x0, _⟩ := List.exists_mem_of_ne_nil l hne
  refine ⟨fun i => l.getD i x0, ?_, ?_, ?_⟩
  · intro i hi j hj h
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h
    exact (List.Nodup.getElem_inj_iff hnd).mp h
  · intro x
    rw [← Finset.mem_toList, ← hlp.mem_iff, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by omega, List.getD_eq_getElem _ _ hi⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by omega, (List.getD_eq_getElem _ _ (by omega)).symm⟩
  · intro i hi
    have hi' : i < l.length := by omega
    show deg w A (l.getD i x0) = C.degs.getD i 0
    rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ (by rw [hwf.dlen]; exact hi)]
    have : (l.map (deg w A))[i]'(by rw [List.length_map]; exact hi') = deg w A l[i] := by
      simp
    rw [← this]
    congr 1

theorem class_bound {C : Cls} (hwf : WF C) {B : ℕ} {exc : List ℕ}
    (hall : ∀ c, c < 2 ^ C.P → Closed C B exc c) {w : V → V → ℕ} {A : Finset V} (hw : Symm w)
    (hs : Simple w A) (hd : degs w A = (C.degs : Multiset ℕ)) {g : V} (hg : g ∈ A) :
    tau w A g ≤ (B : ℤ) ∨ ∃ e c, Lab C w A e ∧ IsCode C w e c ∧ c ∈ exc := by
  obtain ⟨e, hl⟩ := exists_lab hwf hd
  obtain ⟨c, hc⟩ := exists_code hwf hs hl
  obtain ⟨e', c', hl', hc', hleaf⟩ := class_closed hwf hall hw hs c e hl hc
  unfold leafCheck at hleaf
  rw [Bool.or_eq_true] at hleaf
  rcases hleaf with h | h
  · left
    rw [tau_ground hw hg (hl'.memA (i := 0) (by have := hwf.vgt; omega))]
    exact tauLe_sound hwf hw hl' hc' h
  · right
    exact ⟨e', c', hl', hc', by simpa using h⟩

theorem exc_tau {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} {c B : ℕ}
    (hw : Symm w) (hl : Lab C w A e) (hc : IsCode C w e c) (ht : tauLe C B c = true) {g : V}
    (hg : g ∈ A) : tau w A g ≤ (B : ℤ) := by
  rw [tau_ground hw hg (hl.memA (i := 0) (by have := hwf.vgt; omega))]
  exact tauLe_sound hwf hw hl hc ht

end Enum

end A340708F

namespace A340708F

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Enum

def ExcOK (C : Cls) (Bmax T c : ℕ) : Prop :=
  tauLe C Bmax c = true ∧ ∃ certs, excOK C T c certs = true

theorem excs_nil {P : ℕ → Prop} : ∀ c ∈ ([] : List ℕ), P c :=
  fun _ h => absurd h List.not_mem_nil

theorem class_sb {C : Cls} (hwf : wf C = true) {B Bmax T S : ℕ} {exc : List ℕ}
    (hall : ∀ c, c < 2 ^ C.P → Closed C B exc c) (hexc : ∀ c ∈ exc, ExcOK C Bmax T c)
    (hB : B ≤ S) (hBm : Bmax ≤ S) (w : V → V → ℕ) (A : Finset V) (g : V) (hw : Symm w)
    (hs : Simple w A) (hg : g ∈ A) (hd : degs w A = (C.degs : Multiset ℕ)) :
    tau w A g ≤ (S : ℤ) := by
  rcases class_bound (WF.of_wf hwf) hall hw hs hd hg with h | ⟨e, c, hl, hc, hmem⟩
  · have : (B : ℤ) ≤ (S : ℤ) := by exact_mod_cast hB
    exact le_trans h this
  · have h := exc_tau (WF.of_wf hwf) hw hl hc (hexc c hmem).1 hg
    have : (Bmax : ℤ) ≤ (S : ℤ) := by exact_mod_cast hBm
    exact le_trans h this

end Enum

end A340708F

namespace A340708F.Enum

def fld (x i4 : Nat) : Nat := Nat.mod (Nat.shiftRight x i4) 16

def packL : List Nat → Nat
  | [] => 0
  | a :: l => Nat.add a (Nat.mul 16 (packL l))

def swp (s a4 b4 : Nat) : Nat :=
  Nat.add (Nat.sub s (Nat.add (Nat.shiftLeft (fld s a4) a4) (Nat.shiftLeft (fld s b4) b4)))
    (Nat.add (Nat.shiftLeft (fld s b4) a4) (Nat.shiftLeft (fld s a4) b4))

def expd : Nat → Nat → Nat → Nat
  | 0, _, s => s
  | fuel + 1, sw, s =>
    bif Nat.beq sw 0 then s
    else expd fuel (Nat.shiftRight sw 8)
      (swp s (Nat.mul 4 (Nat.mod sw 16)) (Nat.mul 4 (Nat.mod (Nat.shiftRight sw 4) 16)))

def idp : Nat := 18364758544493064720

def enc (v i j : Nat) : Nat :=
  Nat.add (Nat.add (Nat.mul 4 i) (Nat.shiftLeft (Nat.mul 4 j) 6))
    (Nat.shiftLeft (bif Nat.beq (Nat.add j 1) v then Nat.sub (Nat.sub v 1) i else 0) 12)

def fpL (v : Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (i, j) :: rest => enc v i j :: fpL v rest

def bitsF (c : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, k => nb c k :: bitsF c n (Nat.sub k 1)

def mixRow (S : Nat) : List Nat → List Nat → List Nat
  | x :: xs, a :: as => Nat.add (Nat.mul S x) a :: mixRow S xs as
  | _, _ => []

def zeros : Nat → List (List Nat)
  | 0 => []
  | n + 1 => List.replicate n 0 :: zeros n

inductive St where
  | start
  | run (fuel acc S : Nat) (mus : List Nat) (A : List (List Nat))
  | done (r : Bool)

def stepBits (v B : Nat) (bits : List Nat) : St → St
  | St.start => St.run v 1 1 bits (zeros (Nat.sub v 1))
  | St.run (fuel + 1) acc S (m0 :: ms) (a :: as) =>
    bif Nat.beq (Nat.add m0 (sumL (mixRow S bits a))) 0 then St.done (Nat.blt 0 acc) else
    match ms with
    | [] => St.done (Nat.blt 0 acc && Nat.ble m0 (Nat.mul B acc))
    | _ :: _ =>
      St.run fuel
        (Nat.mul acc (Nat.pow (Nat.add m0 (sumL (mixRow S bits a))) (Nat.sub ms.length 1)))
        (Nat.mul (Nat.add m0 (sumL (mixRow S bits a))) S)
        (elimMu (Nat.add m0 (sumL (mixRow S bits a))) m0 ms (mixRow S bits a))
        (elimRows (Nat.add m0 (sumL (mixRow S bits a))) (mixRow S bits a) as)
  | St.run _ _ _ _ _ => St.done false
  | St.done r => St.done r

def resOf : St → Bool
  | St.done r => r
  | _ => false

def stepE (v B b' e : Nat) (st : St) : St :=
  bif Nat.beq (Nat.shiftRight e 12) 0 then st
  else stepBits v B (bitsF b' (Nat.shiftRight e 12) (Nat.sub (Nat.shiftRight e 12) 1)) st

def leafG (C : Cls) (B : Nat) (exc : List Nat) (b : Nat) (st : St) : Bool :=
  resOf (stepBits C.v B [] st) || exc.contains b

def certStep (C : Cls) (p b : Nat) : List Nat → Step
  | [] => Step.cont []
  | c :: cs =>
    bif Nat.beq (Nat.mod c 4096) 0 then
      (bif symCheck C (expd 16 (Nat.div c 4096) idp) p b then Step.stop cs else Step.fail)
    else Step.cont (Nat.sub c 1 :: cs)

def nodeG (C : Cls) (p b : Nat) (certs : List Nat) (k : List Nat → Option (List Nat)) :
    Option (List Nat) :=
  match certStep C p b certs with
  | Step.stop r => some r
  | Step.fail => none
  | Step.cont certs' => k certs'

def kids (dl dh : Bool) (k0 k1 : List Nat → Option (List Nat)) (certs : List Nat) :
    Option (List Nat) :=
  match (bif dl then some certs else k0 certs) with
  | none => none
  | some c1 => bif dh then some c1 else k1 c1

def visitG (C : Cls) (B : Nat) (exc : List Nat) :
    List Nat → Nat → Nat → Nat → Nat → St → List Nat → Option (List Nat)
  | [], p, b, _, _, st, certs =>
    nodeG C p b certs (fun certs' => bif leafG C B exc b st then some certs' else none)
  | e :: rest, p, b, hr, lr, st, certs =>
    nodeG C p b certs (kids
      (Nat.beq (fld lr (Nat.mod e 64)) 0 || Nat.beq (fld lr (Nat.mod (Nat.shiftRight e 6) 64)) 0)
      (Nat.beq (fld hr (Nat.mod e 64)) 0 || Nat.beq (fld hr (Nat.mod (Nat.shiftRight e 6) 64)) 0)
      (fun cs => visitG C B exc rest (Nat.add p 1) (Nat.mul 2 b) hr
        (Nat.sub lr (Nat.add (Nat.shiftLeft 1 (Nat.mod e 64))
          (Nat.shiftLeft 1 (Nat.mod (Nat.shiftRight e 6) 64))))
        (stepE C.v B (Nat.mul 2 b) e st) cs)
      (fun cs => visitG C B exc rest (Nat.add p 1) (Nat.add (Nat.mul 2 b) 1)
        (Nat.sub hr (Nat.add (Nat.shiftLeft 1 (Nat.mod e 64))
          (Nat.shiftLeft 1 (Nat.mod (Nat.shiftRight e 6) 64))))
        lr (stepE C.v B (Nat.add (Nat.mul 2 b) 1) e st) cs))

def stW (v B p b : Nat) : List Nat → Nat → St → St
  | [], _, st => st
  | e :: es, q, st =>
    bif Nat.blt q p then
      stW v B p b es (Nat.add q 1) (stepE v B (Nat.shiftRight b (Nat.sub p (Nat.add q 1))) e st)
    else st

def roomH (C : Cls) (p b : Nat) : List Nat :=
  (List.range' 0 C.v).map (fun k => Nat.sub (C.degs.getD k 0) (ones p b (C.inc.getD k [])))

def roomL (C : Cls) (p b : Nat) : List Nat :=
  (List.range' 0 C.v).map (fun k => Nat.sub (Nat.sub (Nat.sub C.v 1) (C.degs.getD k 0))
    (Nat.sub (decd p (C.inc.getD k [])) (ones p b (C.inc.getD k []))))

def visitRoot (C : Cls) (B : Nat) (exc : List Nat) (fp : List Nat) (p b : Nat)
    (certs : List Nat) : Option (List Nat) :=
  bif (List.range C.v).any (fun i => ovr C p b i) then some certs
  else visitG C B exc (fp.drop p) p b (packL (roomH C p b)) (packL (roomL C p b))
    (stW C.v B p b fp 0 St.start) certs

def runG (C : Cls) (B : Nat) (exc : List Nat) (fp : List Nat) : List Nat → List Nat → Nat → Nat
  | [], certs, nxt => bif certs.isEmpty then nxt else 0
  | r :: rest, certs, nxt =>
    bif Nat.ble (Nat.log2 r) C.P &&
        Nat.beq (Nat.shiftLeft (Nat.sub r (Nat.pow 2 (Nat.log2 r))) (Nat.sub C.P (Nat.log2 r))) nxt then
      match visitRoot C B exc fp (Nat.log2 r) (Nat.sub r (Nat.pow 2 (Nat.log2 r))) certs with
      | some c1 => runG C B exc fp rest c1
          (Nat.shiftLeft (Nat.add (Nat.sub r (Nat.pow 2 (Nat.log2 r))) 1) (Nat.sub C.P (Nat.log2 r)))
      | none => 0
    else 0

def ckG (C : Cls) (B : Nat) (exc : List Nat) (lo : Nat) (roots certs : List Nat) : Nat :=
  bif C.degs.all (fun d => Nat.blt d 16) then runG C B exc (fpL C.v C.pairs) roots certs lo else 0

def wf2 (C : Cls) : Bool :=
  Nat.beq (C.pairs.getD 0 (Nat.sub C.v 1, 0)).1 0 &&
  (List.range C.P).all (fun q =>
    Nat.beq (C.pairs.getD (Nat.add q 1) (Nat.sub C.v 1, 0)).1
      (bif Nat.beq (Nat.add (C.pairs.getD q (0, 0)).2 1) C.v then Nat.add (C.pairs.getD q (0, 0)).1 1
       else (C.pairs.getD q (0, 0)).1))

def rowPairs (i : Nat) : Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, acc => acc
  | n + 1, j, acc => (i, j) :: rowPairs i n (Nat.add j 1) acc

def allPairs (v : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n + 1, i => rowPairs i (Nat.sub (Nat.sub v 1) i) (Nat.add i 1) (allPairs v n (Nat.add i 1))

def mkCls (v : Nat) (degs : List Nat) : Cls where
  v := v
  P := Nat.div (Nat.mul v (Nat.sub v 1)) 2
  pairs := allPairs v v 0
  inc := (List.range v).map (fun i =>
    ((List.range v).filter (fun j => !(Nat.beq j i))).map (fun j => upos v i j))
  degs := degs

end A340708F.Enum

namespace A340708F.Enum

theorem nbeq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem nbeq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  cases hb : Nat.beq a b with
  | true => rfl
  | false => exact absurd h (Nat.ne_of_beq_eq_false hb)

theorem packL_cons (a : ℕ) (l : List ℕ) : packL (a :: l) = a + 16 * packL l := rfl

theorem fld_eq (x i4 : ℕ) : fld x i4 = x / 2 ^ i4 % 16 := by
  show (x >>> i4) % 16 = _
  rw [Nat.shiftRight_eq_div_pow]

theorem pack_add (f g h : ℕ → ℕ) : ∀ (n s : ℕ), (∀ k, s ≤ k → k < s + n → f k + g k = h k) →
    packL ((List.range' s n).map f) + packL ((List.range' s n).map g) =
      packL ((List.range' s n).map h)
  | 0, _, _ => rfl
  | n + 1, s, hk => by
    have ih := pack_add f g h n (s + 1) (fun k h1 h2 => hk k (by omega) (by omega))
    have h0 := hk s (le_refl _) (by omega)
    rw [List.range'_succ, List.map_cons, List.map_cons, List.map_cons, packL_cons, packL_cons,
      packL_cons]
    omega

theorem pack_ind (i : ℕ) : ∀ (n s : ℕ),
    packL ((List.range' s n).map (fun k => if k = i then 1 else 0)) =
      if s ≤ i ∧ i < s + n then 16 ^ (i - s) else 0
  | 0, s => by
    have : ¬(s ≤ i ∧ i < s + 0) := by omega
    rw [if_neg this]
    rfl
  | n + 1, s => by
    rw [List.range'_succ, List.map_cons, packL_cons, pack_ind i n (s + 1)]
    by_cases h1 : s = i
    · subst h1
      have h2 : ¬(s + 1 ≤ s ∧ s < s + 1 + n) := by omega
      have h3 : s ≤ s ∧ s < s + (n + 1) := by omega
      rw [if_pos rfl, if_neg h2, if_pos h3, Nat.sub_self]
      rfl
    · rw [if_neg h1]
      by_cases h2 : s + 1 ≤ i ∧ i < s + 1 + n
      · have h3 : s ≤ i ∧ i < s + (n + 1) := by omega
        rw [if_pos h2, if_pos h3]
        have : i - s = (i - (s + 1)) + 1 := by omega
        rw [this, pow_succ]
        omega
      · have h3 : ¬(s ≤ i ∧ i < s + (n + 1)) := by omega
        rw [if_neg h2, if_neg h3]

theorem fld_pack (f : ℕ → ℕ) (hf : ∀ k, f k < 16) : ∀ (n s i : ℕ), s ≤ i → i < s + n →
    fld (packL ((List.range' s n).map f)) (4 * (i - s)) = f i
  | 0, s, i, h1, h2 => by omega
  | n + 1, s, i, h1, h2 => by
    rw [List.range'_succ, List.map_cons, packL_cons, fld_eq]
    have hs := hf s
    by_cases h : i = s
    · subst h
      rw [Nat.sub_self, Nat.mul_zero, pow_zero, Nat.div_one]
      omega
    · have ih := fld_pack f hf n (s + 1) i (by omega) (by omega)
      rw [fld_eq] at ih
      have e : 4 * (i - s) = 4 + 4 * (i - (s + 1)) := by omega
      rw [e, pow_add, ← Nat.div_div_eq_div_mul]
      have e2 : (f s + 16 * packL ((List.range' (s + 1) n).map f)) / 2 ^ 4 =
          packL ((List.range' (s + 1) n).map f) := by
        norm_num
        omega
      rw [e2]
      exact ih

theorem room_fld {v : ℕ} {f : ℕ → ℕ} (hf : ∀ k, f k < 16) {i : ℕ} (hi : i < v) :
    fld (packL ((List.range' 0 v).map f)) (4 * i) = f i := by
  have := fld_pack f hf v 0 i (Nat.zero_le _) (by omega)
  rwa [Nat.sub_zero] at this

theorem shl_one (i : ℕ) : 1 <<< (4 * i) = 16 ^ i := by
  rw [Nat.shiftLeft_eq, one_mul, pow_mul]
  norm_num

theorem room_sub {v : ℕ} {f : ℕ → ℕ} {i j : ℕ} (hi : i < v) (hj : j < v) (hij : i ≠ j)
    (h1 : 1 ≤ f i) (h2 : 1 ≤ f j) :
    packL ((List.range' 0 v).map f) - (1 <<< (4 * i) + 1 <<< (4 * j)) =
      packL ((List.range' 0 v).map
        (fun k => f k - (if k = i then 1 else 0) - (if k = j then 1 else 0))) := by
  have a1 := pack_add (fun k => f k - (if k = i then 1 else 0) - (if k = j then 1 else 0))
      (fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)) f v 0 (by
        intro k _ _
        show f k - (if k = i then 1 else 0) - (if k = j then 1 else 0) +
          ((if k = i then 1 else 0) + (if k = j then 1 else 0)) = f k
        by_cases e1 : k = i
        · subst e1
          rw [if_pos rfl, if_neg hij]
          omega
        · by_cases e2 : k = j
          · subst e2
            rw [if_neg e1, if_pos rfl]
            omega
          · rw [if_neg e1, if_neg e2]
            omega)
  have a2 := pack_add (fun k => if k = i then 1 else 0) (fun k => if k = j then 1 else 0)
      (fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)) v 0 (fun _ _ _ => rfl)
  have hi' : 0 ≤ i ∧ i < 0 + v := by omega
  have hj' : 0 ≤ j ∧ j < 0 + v := by omega
  rw [pack_ind i v 0, pack_ind j v 0, if_pos hi', if_pos hj', Nat.sub_zero, Nat.sub_zero] at a2
  rw [shl_one, shl_one]
  omega

theorem shr_two (b x m : ℕ) (hx : x < 2) : (2 * b + x) >>> (m + 1) = b >>> m := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_succ, Nat.mul_comm (2 ^ m) 2,
    ← Nat.div_div_eq_div_mul]
  congr 1
  omega

theorem pb_succ (p b x q : ℕ) (hx : x < 2) (hq : q < p) :
    pb (p + 1) (2 * b + x) q = pb p b q := by
  show ((2 * b + x) >>> (p + 1 - 1 - q)) % 2 = (b >>> (p - 1 - q)) % 2
  have e : p + 1 - 1 - q = (p - 1 - q) + 1 := by omega
  rw [e, shr_two b x _ hx]

theorem pb_last (p b x : ℕ) (hx : x < 2) : pb (p + 1) (2 * b + x) p = x := by
  show ((2 * b + x) >>> (p + 1 - 1 - p)) % 2 = x
  have e : p + 1 - 1 - p = 0 := by omega
  rw [e, Nat.shiftRight_zero]
  omega

theorem ones_step (p b x : ℕ) (hx : x < 2) : ∀ L : List ℕ,
    ones (p + 1) (2 * b + x) L = ones p b L + x * L.count p
  | [] => by
    show 0 = 0 + x * 0
    omega
  | q :: qs => by
    have ih := ones_step p b x hx qs
    rw [ones_cons, ones_cons, ih]
    by_cases h1 : q < p
    · have h2 : q < p + 1 := by omega
      have h3 : q ≠ p := by omega
      rw [if_pos h1, if_pos h2, pb_succ p b x q hx h1, List.count_cons_of_ne h3]
      omega
    · by_cases h2 : q = p
      · subst h2
        have h3 : q < q + 1 := by omega
        rw [if_neg h1, if_pos h3, pb_last q b x hx, List.count_cons_self, Nat.mul_succ]
        omega
      · have h3 : ¬q < p + 1 := by omega
        rw [if_neg h1, if_neg h3, List.count_cons_of_ne h2]

theorem decd_step (p : ℕ) : ∀ L : List ℕ, decd (p + 1) L = decd p L + L.count p
  | [] => rfl
  | q :: qs => by
    have ih := decd_step p qs
    rw [decd_cons, decd_cons, ih]
    by_cases h1 : q < p
    · have h2 : q < p + 1 := by omega
      have h3 : q ≠ p := by omega
      rw [if_pos h1, if_pos h2, List.count_cons_of_ne h3]
      omega
    · by_cases h2 : q = p
      · subst h2
        have h3 : q < q + 1 := by omega
        rw [if_neg h1, if_pos h3, List.count_cons_self]
        omega
      · have h3 : ¬q < p + 1 := by omega
        rw [if_neg h1, if_neg h3, List.count_cons_of_ne h2]

theorem ones_step0 (p b : ℕ) (L : List ℕ) : ones (p + 1) (2 * b) L = ones p b L := by
  have h := ones_step p b 0 (by omega) L
  simpa using h

theorem ones_le_decd (p b : ℕ) : ∀ L : List ℕ, ones p b L ≤ decd p L
  | [] => le_rfl
  | q :: qs => by
    have ih := ones_le_decd p b qs
    have := pb_le p b q
    rw [ones_cons, decd_cons]
    split_ifs <;> omega

theorem mem_inc_left {C : Cls} (hwf : WF C) {i j : ℕ} (hij : i < j) (hj : j < C.v) :
    pos C.v i j ∈ C.inc.getD i [] := by
  rw [hwf.incOK i (by omega), List.mem_map]
  refine ⟨j, ?_, ?_⟩
  · rw [List.mem_filter, List.mem_range]
    refine ⟨hj, ?_⟩
    rw [nbeq_false (by omega : j ≠ i)]
    rfl
  · unfold upos
    rw [blt_true hij]
    rfl

theorem mem_inc_right {C : Cls} (hwf : WF C) {i j : ℕ} (hij : i < j) (hj : j < C.v) :
    pos C.v i j ∈ C.inc.getD j [] := by
  rw [hwf.incOK j hj, List.mem_map]
  refine ⟨i, ?_, ?_⟩
  · rw [List.mem_filter, List.mem_range]
    refine ⟨by omega, ?_⟩
    rw [nbeq_false (by omega : i ≠ j)]
    rfl
  · unfold upos
    rw [blt_false (by omega : ¬j < i)]
    rfl

def RoomH (C : Cls) (p b hr : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ k, f k < 16) ∧ hr = packL ((List.range' 0 C.v).map f) ∧
    ∀ k, k < C.v → C.degs.getD k 0 ≤ f k + ones p b (C.inc.getD k [])

def RoomL (C : Cls) (p b lr : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ k, f k < 16) ∧ lr = packL ((List.range' 0 C.v).map f) ∧
    ∀ k, k < C.v → C.v - 1 - C.degs.getD k 0 + ones p b (C.inc.getD k []) ≤
      f k + decd p (C.inc.getD k [])

section step

variable {C : Cls} (hwf : WF C) {p b i j : ℕ} (hpP : p < C.P)
  (hpair : C.pairs.getD p (0, 0) = (i, j))

include hwf hpP hpair

theorem pair_facts : i < j ∧ j < C.v ∧ 1 ≤ (C.inc.getD i []).count p ∧
    1 ≤ (C.inc.getD j []).count p := by
  obtain ⟨h1, h2, h3⟩ := hwf.pairOK p hpP
  rw [hpair] at h1 h2 h3
  have h1' : i < j := h1
  have h2' : j < C.v := h2
  have h3' : pos C.v i j = p := h3
  refine ⟨h1', h2', ?_, ?_⟩
  · rw [← h3']
    exact List.count_pos_iff.mpr (mem_inc_left hwf h1' h2')
  · rw [← h3']
    exact List.count_pos_iff.mpr (mem_inc_right hwf h1' h2')

theorem dead_edge {hr : ℕ} (hH : RoomH C p b hr)
    (hd : (Nat.beq (fld hr (4 * i)) 0 || Nat.beq (fld hr (4 * j)) 0) = true) :
    ∃ k, ovr C (p + 1) (2 * b + 1) k = true := by
  obtain ⟨hij, hjv, hci, hcj⟩ := pair_facts hwf hpP hpair
  obtain ⟨f, hf, rfl, hle⟩ := hH
  rw [room_fld hf (by omega : i < C.v), room_fld hf hjv, Bool.or_eq_true] at hd
  rcases hd with hd | hd
  · have h0 := Nat.eq_of_beq_eq_true hd
    have h1 := hle i (by omega)
    have h2 := ones_step p b 1 (by omega) (C.inc.getD i [])
    refine ⟨i, ?_⟩
    unfold ovr
    rw [Bool.or_eq_true]
    left
    exact blt_true (by omega)
  · have h0 := Nat.eq_of_beq_eq_true hd
    have h1 := hle j hjv
    have h2 := ones_step p b 1 (by omega) (C.inc.getD j [])
    refine ⟨j, ?_⟩
    unfold ovr
    rw [Bool.or_eq_true]
    left
    exact blt_true (by omega)

theorem dead_non {lr : ℕ} (hL : RoomL C p b lr)
    (hd : (Nat.beq (fld lr (4 * i)) 0 || Nat.beq (fld lr (4 * j)) 0) = true) :
    ∃ k, ovr C (p + 1) (2 * b) k = true := by
  obtain ⟨hij, hjv, hci, hcj⟩ := pair_facts hwf hpP hpair
  obtain ⟨f, hf, rfl, hle⟩ := hL
  rw [room_fld hf (by omega : i < C.v), room_fld hf hjv, Bool.or_eq_true] at hd
  rcases hd with hd | hd
  · have h0 := Nat.eq_of_beq_eq_true hd
    have h1 := hle i (by omega)
    have h2 := ones_step0 p b (C.inc.getD i [])
    have h3 := decd_step p (C.inc.getD i [])
    refine ⟨i, ?_⟩
    unfold ovr
    rw [Bool.or_eq_true]
    right
    refine blt_true ?_
    show C.v - 1 - C.degs.getD i 0 <
      decd (p + 1) (C.inc.getD i []) - ones (p + 1) (2 * b) (C.inc.getD i [])
    omega
  · have h0 := Nat.eq_of_beq_eq_true hd
    have h1 := hle j hjv
    have h2 := ones_step0 p b (C.inc.getD j [])
    have h3 := decd_step p (C.inc.getD j [])
    refine ⟨j, ?_⟩
    unfold ovr
    rw [Bool.or_eq_true]
    right
    refine blt_true ?_
    show C.v - 1 - C.degs.getD j 0 <
      decd (p + 1) (C.inc.getD j []) - ones (p + 1) (2 * b) (C.inc.getD j [])
    omega

theorem roomH_non {hr : ℕ} (hH : RoomH C p b hr) : RoomH C (p + 1) (2 * b) hr := by
  obtain ⟨f, hf, he, hle⟩ := hH
  refine ⟨f, hf, he, fun k hk => ?_⟩
  rw [ones_step0]
  exact hle k hk

theorem roomL_edge {lr : ℕ} (hL : RoomL C p b lr) : RoomL C (p + 1) (2 * b + 1) lr := by
  obtain ⟨f, hf, he, hle⟩ := hL
  refine ⟨f, hf, he, fun k hk => ?_⟩
  have h2 := ones_step p b 1 (by omega) (C.inc.getD k [])
  have h3 := decd_step p (C.inc.getD k [])
  have h4 := hle k hk
  omega

theorem roomH_edge {hr : ℕ} (hH : RoomH C p b hr)
    (hd : (Nat.beq (fld hr (4 * i)) 0 || Nat.beq (fld hr (4 * j)) 0) = false) :
    RoomH C (p + 1) (2 * b + 1) (hr - (1 <<< (4 * i) + 1 <<< (4 * j))) := by
  obtain ⟨hij, hjv, hci, hcj⟩ := pair_facts hwf hpP hpair
  obtain ⟨f, hf, rfl, hle⟩ := hH
  rw [room_fld hf (by omega : i < C.v), room_fld hf hjv, Bool.or_eq_false_iff] at hd
  have hfi : 1 ≤ f i := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false hd.1)
  have hfj : 1 ≤ f j := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false hd.2)
  refine ⟨fun k => f k - (if k = i then 1 else 0) - (if k = j then 1 else 0), fun k => ?_,
    room_sub (by omega) hjv (by omega) hfi hfj, fun k hk => ?_⟩
  · have := hf k
    show f k - (if k = i then 1 else 0) - (if k = j then 1 else 0) < 16
    omega
  · have h2 := ones_step p b 1 (by omega) (C.inc.getD k [])
    have h4 := hle k hk
    show C.degs.getD k 0 ≤ f k - (if k = i then 1 else 0) - (if k = j then 1 else 0) +
      ones (p + 1) (2 * b + 1) (C.inc.getD k [])
    by_cases e1 : k = i
    · subst e1
      rw [if_pos rfl, if_neg (by omega : k ≠ j)]
      omega
    · by_cases e2 : k = j
      · subst e2
        rw [if_neg e1, if_pos rfl]
        omega
      · rw [if_neg e1, if_neg e2]
        omega

theorem roomL_non {lr : ℕ} (hL : RoomL C p b lr)
    (hd : (Nat.beq (fld lr (4 * i)) 0 || Nat.beq (fld lr (4 * j)) 0) = false) :
    RoomL C (p + 1) (2 * b) (lr - (1 <<< (4 * i) + 1 <<< (4 * j))) := by
  obtain ⟨hij, hjv, hci, hcj⟩ := pair_facts hwf hpP hpair
  obtain ⟨f, hf, rfl, hle⟩ := hL
  rw [room_fld hf (by omega : i < C.v), room_fld hf hjv, Bool.or_eq_false_iff] at hd
  have hfi : 1 ≤ f i := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false hd.1)
  have hfj : 1 ≤ f j := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false hd.2)
  refine ⟨fun k => f k - (if k = i then 1 else 0) - (if k = j then 1 else 0), fun k => ?_,
    room_sub (by omega) hjv (by omega) hfi hfj, fun k hk => ?_⟩
  · have := hf k
    show f k - (if k = i then 1 else 0) - (if k = j then 1 else 0) < 16
    omega
  · have h2 := ones_step0 p b (C.inc.getD k [])
    have h3 := decd_step p (C.inc.getD k [])
    have h4 := hle k hk
    show C.v - 1 - C.degs.getD k 0 + ones (p + 1) (2 * b) (C.inc.getD k []) ≤
      f k - (if k = i then 1 else 0) - (if k = j then 1 else 0) +
        decd (p + 1) (C.inc.getD k [])
    by_cases e1 : k = i
    · subst e1
      rw [if_pos rfl, if_neg (by omega : k ≠ j)]
      omega
    · by_cases e2 : k = j
      · subst e2
        rw [if_neg e1, if_pos rfl]
        omega
      · rw [if_neg e1, if_neg e2]
        omega

end step

theorem enc_i (v i j : ℕ) (hi : i < 16) : Nat.mod (enc v i j) 64 = 4 * i := by
  show (4 * i + (4 * j) <<< 6 + (bif Nat.beq (j + 1) v then v - 1 - i else 0) <<< 12) % 64 = 4 * i
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have e6 : (2 : ℕ) ^ 6 = 64 := by norm_num
  have e12 : (2 : ℕ) ^ 12 = 4096 := by norm_num
  rw [e6, e12]
  omega

theorem enc_j (v i j : ℕ) (hi : i < 16) (hj : j < 16) :
    Nat.mod (Nat.shiftRight (enc v i j) 6) 64 = 4 * j := by
  show ((4 * i + (4 * j) <<< 6 + (bif Nat.beq (j + 1) v then v - 1 - i else 0) <<< 12) >>> 6) % 64
    = 4 * j
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have e6 : (2 : ℕ) ^ 6 = 64 := by norm_num
  have e12 : (2 : ℕ) ^ 12 = 4096 := by norm_num
  rw [e6, e12]
  omega

theorem enc_n (v i j : ℕ) (hi : i < 16) (hj : j < 16) :
    Nat.shiftRight (enc v i j) 12 = (bif Nat.beq (j + 1) v then v - 1 - i else 0) := by
  show (4 * i + (4 * j) <<< 6 + (bif Nat.beq (j + 1) v then v - 1 - i else 0) <<< 12) >>> 12 = _
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have e6 : (2 : ℕ) ^ 6 = 64 := by norm_num
  have e12 : (2 : ℕ) ^ 12 = 4096 := by norm_num
  rw [e6, e12]
  omega

theorem stepE_enc (v B b' i j : ℕ) (st : St) (hi : i < 16) (hj : j < 16) (hij : i < j)
    (hjv : j < v) :
    stepE v B b' (enc v i j) st =
      if j + 1 = v then stepBits v B (bitsF b' (v - 1 - i) (v - 1 - i - 1)) st else st := by
  show (bif Nat.beq (Nat.shiftRight (enc v i j) 12) 0 then st
    else stepBits v B (bitsF b' (Nat.shiftRight (enc v i j) 12)
      (Nat.sub (Nat.shiftRight (enc v i j) 12) 1)) st) = _
  rw [enc_n v i j hi hj]
  by_cases h : j + 1 = v
  · rw [if_pos h, nbeq_true h]
    simp only [cond_true]
    rw [nbeq_false (by omega : v - 1 - i ≠ 0)]
    rfl
  · rw [if_neg h, nbeq_false h]
    rfl

theorem fpL_drop (v : ℕ) : ∀ (l : List (ℕ × ℕ)) (p : ℕ), (fpL v l).drop p = fpL v (l.drop p)
  | [], p => by cases p <;> rfl
  | (_, _) :: _, 0 => rfl
  | (_, _) :: rest, p + 1 => fpL_drop v rest p

theorem drop_getD {α : Type} (d : α) : ∀ (l : List α) (p : ℕ), p < l.length →
    l.drop p = l.getD p d :: l.drop (p + 1)
  | [], p, h => by simp at h
  | a :: l, 0, _ => rfl
  | a :: l, p + 1, h => by
    have := drop_getD d l p (by simpa using h)
    show l.drop p = (a :: l).getD (p + 1) d :: l.drop (p + 1)
    rw [List.getD_cons_succ]
    exact this

theorem getD_default {α : Type} {l : List α} {i : ℕ} (h : i < l.length) (d d' : α) :
    l.getD i d = l.getD i d' := by
  simp [List.getD, List.getElem?_eq_getElem h]

theorem stW_done (v B p b : ℕ) : ∀ (es : List ℕ) (q : ℕ) (st : St), p ≤ q →
    stW v B p b es q st = st
  | [], _, _, _ => rfl
  | e :: es, q, st, h => by
    show (bif Nat.blt q p then
      stW v B p b es (Nat.add q 1) (stepE v B (Nat.shiftRight b (Nat.sub p (Nat.add q 1))) e st)
      else st) = st
    rw [blt_false (by omega)]
    rfl

theorem stW_succ (v B p b x e : ℕ) (rest : List ℕ) (hx : x < 2) :
    ∀ (es : List ℕ) (q : ℕ) (st : St), q ≤ p → es.drop (p - q) = e :: rest →
      stW v B (p + 1) (2 * b + x) es q st = stepE v B (2 * b + x) e (stW v B p b es q st)
  | [], q, st, _, hd => by simp at hd
  | e0 :: es, q, st, hq, hd => by
    have hL : stW v B (p + 1) (2 * b + x) (e0 :: es) q st = (bif Nat.blt q (p + 1) then
        stW v B (p + 1) (2 * b + x) es (q + 1)
          (stepE v B ((2 * b + x) >>> (p + 1 - (q + 1))) e0 st) else st) := rfl
    have hR : stW v B p b (e0 :: es) q st = (bif Nat.blt q p then
        stW v B p b es (q + 1) (stepE v B (b >>> (p - (q + 1))) e0 st) else st) := rfl
    rw [hL, hR]
    by_cases h : q < p
    · have e1 : p - q = (p - (q + 1)) + 1 := by omega
      rw [e1, List.drop_succ_cons] at hd
      have ih := stW_succ v B p b x e rest hx es (q + 1)
        (stepE v B (b >>> (p - (q + 1))) e0 st) (by omega) hd
      have e2 : (2 * b + x) >>> (p + 1 - (q + 1)) = b >>> (p - (q + 1)) := by
        have : p + 1 - (q + 1) = (p - (q + 1)) + 1 := by omega
        rw [this, shr_two b x _ hx]
      rw [blt_true h, blt_true (by omega : q < p + 1), e2]
      exact ih
    · have hqp : q = p := by omega
      subst hqp
      rw [Nat.sub_self, List.drop_zero] at hd
      injection hd with h1 h2
      subst h1
      rw [blt_false h, blt_true (by omega : q < q + 1), stW_done v B (q + 1) _ es (q + 1) _ (le_refl _),
        Nat.sub_self, Nat.shiftRight_zero]
      rfl

theorem nb_shr (c s k : ℕ) : nb (c >>> s) k = nb c (s + k) := by
  show ((c >>> s) >>> k) % 2 = (c >>> (s + k)) % 2
  rw [← Nat.shiftRight_add]

theorem bitsF_row (v P c i s : ℕ) : ∀ (n j0 k : ℕ),
    (∀ m, m < n → s + (k - m) = P - 1 - pos v i (j0 + m)) →
    bitsF (c >>> s) n k = (List.range' j0 n).map (fun j => nb c (P - 1 - pos v i j))
  | 0, _, _, _ => rfl
  | n + 1, j0, k, h => by
    have h0 := h 0 (by omega)
    rw [Nat.sub_zero, Nat.add_zero] at h0
    have ih := bitsF_row v P c i s n (j0 + 1) (k - 1) (fun m hm => by
      have := h (m + 1) (by omega)
      rw [show j0 + 1 + m = j0 + (m + 1) by omega, ← this]
      omega)
    show nb (c >>> s) k :: bitsF (c >>> s) n (k - 1) = _
    rw [List.range'_succ, List.map_cons, nb_shr, h0, ih]

theorem row_bits {C : Cls} {q i j : ℕ} (hq : q < C.P) (hpos : pos C.v i j = q) (hij : i < j)
    (hjv : j + 1 = C.v) (c : ℕ) :
    bitsF (c >>> (C.P - (q + 1))) (C.v - 1 - i) (C.v - 1 - i - 1) = rowOf C.v C.P c i := by
  unfold rowOf
  apply bitsF_row
  intro m hm
  subst hpos
  unfold pos at hq ⊢
  omega

structure WF2 (C : Cls) : Prop where
  row0 : (C.pairs.getD 0 (C.v - 1, 0)).1 = 0
  rowS : ∀ q, q < C.P → (C.pairs.getD (q + 1) (C.v - 1, 0)).1 =
    if (C.pairs.getD q (0, 0)).2 + 1 = C.v then (C.pairs.getD q (0, 0)).1 + 1
    else (C.pairs.getD q (0, 0)).1

theorem WF2.of_wf2 {C : Cls} (h : wf2 C = true) : WF2 C := by
  unfold wf2 at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨Nat.eq_of_beq_eq_true h1, fun q hq => ?_⟩
  have h3 := Nat.eq_of_beq_eq_true (h2 q hq)
  by_cases hc : (C.pairs.getD q (0, 0)).2 + 1 = C.v
  · rw [if_pos hc]
    have hb : Nat.beq (Nat.add (C.pairs.getD q (0, 0)).2 1) C.v = true := nbeq_true hc
    rw [hb] at h3
    exact h3
  · rw [if_neg hc]
    have hb : Nat.beq (Nat.add (C.pairs.getD q (0, 0)).2 1) C.v = false := nbeq_false hc
    rw [hb] at h3
    exact h3

def stF (v B : ℕ) (rows : List (List ℕ)) (st : St) : St :=
  rows.foldl (fun st x => stepBits v B x st) st

theorem path_state {C : Cls} (hwf : WF C) (hw2 : WF2 C) (B c : ℕ) : ∀ q, q ≤ C.P →
    stW C.v B q (c >>> (C.P - q)) (fpL C.v C.pairs) 0 St.start =
      stF C.v B ((List.range (C.pairs.getD q (C.v - 1, 0)).1).map (rowOf C.v C.P c)) St.start
  | 0, _ => by
    rw [stW_done _ _ _ _ _ _ _ (le_refl 0), hw2.row0]
    rfl
  | q + 1, hq => by
    have ih := path_state hwf hw2 B c q (by omega)
    have hqP : q < C.P := by omega
    have hpl : q < C.pairs.length := by rw [hwf.plen]; exact hqP
    obtain ⟨hij, hjv, hpos⟩ := hwf.pairOK q hqP
    have hrow := hw2.rowS q hqP
    rw [getD_default hpl (C.v - 1, 0) (0, 0)] at ih
    have hdrop : (fpL C.v C.pairs).drop (q - 0) =
        enc C.v (C.pairs.getD q (0, 0)).1 (C.pairs.getD q (0, 0)).2 ::
          fpL C.v (C.pairs.drop (q + 1)) := by
      rw [Nat.sub_zero, fpL_drop, drop_getD (0, 0) C.pairs q hpl]
      rfl
    generalize C.pairs.getD q (0, 0) = pr at hij hjv hpos hrow ih hdrop
    obtain ⟨i, j⟩ := pr
    have hij' : i < j := hij
    have hjv' : j < C.v := hjv
    have hpos' : pos C.v i j = q := hpos
    have hv16 := hwf.vlt
    have hx : c >>> (C.P - (q + 1)) =
        2 * (c >>> (C.P - q)) + (c >>> (C.P - (q + 1))) % 2 := by
      have e : C.P - q = (C.P - (q + 1)) + 1 := by omega
      rw [e, Nat.shiftRight_succ]
      omega
    have hs := stW_succ C.v B q (c >>> (C.P - q)) ((c >>> (C.P - (q + 1))) % 2) (enc C.v i j)
      (fpL C.v (C.pairs.drop (q + 1))) (Nat.mod_lt _ (by norm_num)) (fpL C.v C.pairs) 0 St.start
      (Nat.zero_le _) hdrop
    rw [← hx, ih, stepE_enc C.v B _ i j _ (by omega) (by omega) hij' hjv'] at hs
    rw [hs, hrow]
    show _ = stF C.v B ((List.range (if j + 1 = C.v then i + 1 else i)).map (rowOf C.v C.P c))
      St.start
    by_cases h : j + 1 = C.v
    · rw [if_pos h, if_pos h, row_bits hqP hpos' hij' h c, List.range_succ, List.map_append]
      show _ = List.foldl _ _ _
      rw [List.foldl_append]
      rfl
    · rw [if_neg h, if_neg h]

def detLe (B : ℕ) : ℕ → ℕ → List ℕ → List (List ℕ) → Bool
  | 0, _, _, _ => false
  | fuel + 1, acc, m0 :: ms, c :: rs =>
    bif Nat.beq (Nat.add m0 (sumL c)) 0 then Nat.blt 0 acc else
    match ms with
    | [] => Nat.blt 0 acc && Nat.ble m0 (Nat.mul B acc)
    | _ :: _ =>
      detLe B fuel (Nat.mul acc (Nat.pow (Nat.add m0 (sumL c)) (Nat.sub ms.length 1)))
        (elimMu (Nat.add m0 (sumL c)) m0 ms c) (elimRows (Nat.add m0 (sumL c)) c rs)
  | _ + 1, _, _, _ => false

def mixRows (S : ℕ) : List (List ℕ) → List (List ℕ) → List (List ℕ)
  | x :: xs, a :: as => mixRow S x a :: mixRows S xs as
  | _, _ => []

def fin (B : ℕ) : St → List (List ℕ) → Bool
  | St.start, _ => false
  | St.run fuel acc S mus A, X => detLe B fuel acc mus (mixRows S X A)
  | St.done r, _ => r

theorem zipW_mix (p ci S : ℕ) : ∀ (x a c' : List ℕ),
    zipW p ci (mixRow S x a) c' = mixRow (p * S) x (zipW p ci a c')
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | x0 :: xs, a0 :: as, cj :: cs => by
    show (p * (S * x0 + a0) + ci * cj) :: zipW p ci (mixRow S xs as) cs =
      (p * S * x0 + (p * a0 + ci * cj)) :: mixRow (p * S) xs (zipW p ci as cs)
    rw [zipW_mix p ci S xs as cs]
    congr 1
    ring

theorem elimRows_mix (p S : ℕ) : ∀ (c : List ℕ) (X A : List (List ℕ)),
    elimRows p c (mixRows S X A) = mixRows (p * S) X (elimRows p c A)
  | [], X, A => by cases X <;> cases A <;> rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | ci :: c', x :: xs, a :: as => by
    show zipW p ci (mixRow S x a) c' :: elimRows p c' (mixRows S xs as) =
      mixRow (p * S) x (zipW p ci a c') :: mixRows (p * S) xs (elimRows p c' as)
    rw [zipW_mix, elimRows_mix p S c' xs as]

theorem stepBits_ne (v B : ℕ) (x : List ℕ) : ∀ st, stepBits v B x st ≠ St.start
  | St.start => fun h => by cases h
  | St.done _ => fun h => by cases h
  | St.run 0 _ _ _ _ => fun h => by cases h
  | St.run (_ + 1) _ _ [] _ => fun h => by cases h
  | St.run (_ + 1) _ _ (_ :: _) [] => fun h => by cases h
  | St.run (fuel + 1) acc S (m0 :: []) (a :: as) => by
    show (bif Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 then St.done (Nat.blt 0 acc)
      else St.done (Nat.blt 0 acc && Nat.ble m0 (Nat.mul B acc))) ≠ St.start
    cases Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 <;> exact fun h => by cases h
  | St.run (fuel + 1) acc S (m0 :: m1 :: ms) (a :: as) => by
    show (bif Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 then St.done (Nat.blt 0 acc)
      else St.run fuel _ _ _ _) ≠ St.start
    cases Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 <;> exact fun h => by cases h

theorem fin_step (v B : ℕ) (x : List ℕ) (X : List (List ℕ)) : ∀ st, st ≠ St.start →
    fin B (stepBits v B x st) X = fin B st (x :: X)
  | St.start, h => absurd rfl h
  | St.done _, _ => rfl
  | St.run 0 _ _ _ _, _ => rfl
  | St.run (_ + 1) _ _ [] _, _ => rfl
  | St.run (_ + 1) _ _ (_ :: _) [], _ => rfl
  | St.run (fuel + 1) acc S (m0 :: []) (a :: as), _ => by
    show fin B (bif Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 then St.done (Nat.blt 0 acc)
      else St.done (Nat.blt 0 acc && Nat.ble m0 (Nat.mul B acc))) X =
      (bif Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 then Nat.blt 0 acc
      else (Nat.blt 0 acc && Nat.ble m0 (Nat.mul B acc)))
    cases Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 <;> rfl
  | St.run (fuel + 1) acc S (m0 :: m1 :: ms) (a :: as), _ => by
    show fin B (bif Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 then St.done (Nat.blt 0 acc)
      else St.run fuel
        (Nat.mul acc (Nat.pow (Nat.add m0 (sumL (mixRow S x a))) (Nat.sub (m1 :: ms).length 1)))
        (Nat.mul (Nat.add m0 (sumL (mixRow S x a))) S)
        (elimMu (Nat.add m0 (sumL (mixRow S x a))) m0 (m1 :: ms) (mixRow S x a))
        (elimRows (Nat.add m0 (sumL (mixRow S x a))) (mixRow S x a) as)) X =
      (bif Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 then Nat.blt 0 acc
      else detLe B fuel
        (Nat.mul acc (Nat.pow (Nat.add m0 (sumL (mixRow S x a))) (Nat.sub (m1 :: ms).length 1)))
        (elimMu (Nat.add m0 (sumL (mixRow S x a))) m0 (m1 :: ms) (mixRow S x a))
        (elimRows (Nat.add m0 (sumL (mixRow S x a))) (mixRow S x a) (mixRows S X as)))
    cases Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 with
    | true => rfl
    | false =>
      show detLe B fuel _ _ (mixRows (Nat.mul (Nat.add m0 (sumL (mixRow S x a))) S) X
        (elimRows (Nat.add m0 (sumL (mixRow S x a))) (mixRow S x a) as)) = _
      rw [elimRows_mix]
      rfl

theorem detLe_nil (B : ℕ) : ∀ (fuel acc : ℕ) (mus : List ℕ), detLe B fuel acc mus [] = false
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | _ + 1, _, _ :: _ => rfl

theorem resOf_fin (B : ℕ) : ∀ st, resOf st = fin B st []
  | St.start => rfl
  | St.done _ => rfl
  | St.run fuel acc S mus A => by
    show false = detLe B fuel acc mus (mixRows S [] A)
    rw [show mixRows S [] A = [] from rfl, detLe_nil]

theorem fin_fold (v B : ℕ) : ∀ (rows : List (List ℕ)) (st : St), st ≠ St.start →
    resOf (stF v B rows st) = fin B st rows
  | [], st, _ => resOf_fin B st
  | x :: rows, st, h => by
    show resOf (stF v B rows (stepBits v B x st)) = _
    rw [fin_fold v B rows _ (stepBits_ne v B x st), fin_step v B x rows st h]

def decr : ℕ → List ℕ
  | 0 => []
  | n + 1 => n :: decr n

theorem mixRow_zero : ∀ (x : List ℕ) (n : ℕ), x.length = n →
    mixRow 1 x (List.replicate n 0) = x
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | x0 :: xs, n + 1, h => by
    show (1 * x0 + 0) :: mixRow 1 xs (List.replicate n 0) = x0 :: xs
    rw [mixRow_zero xs n (by simpa using h)]
    simp

theorem mix_zeros : ∀ (n : ℕ) (X : List (List ℕ)), X.map List.length = decr n →
    mixRows 1 X (zeros n) = X
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp [decr] at h
  | _ + 1, [], h => by simp [decr] at h
  | n + 1, x :: xs, h => by
    have h' : x.length :: xs.map List.length = n :: decr n := h
    injection h' with h1 h2
    show mixRow 1 x (List.replicate n 0) :: mixRows 1 xs (zeros n) = x :: xs
    rw [mixRow_zero x n h1, mix_zeros n xs h2]

theorem rows_len (v P c : ℕ) : ∀ (n s : ℕ), s + n = v →
    ((List.range' s n).map (rowOf v P c)).map List.length = decr n
  | 0, _, _ => rfl
  | n + 1, s, h => by
    rw [List.range'_succ, List.map_cons, List.map_cons, rows_len v P c n (s + 1) (by omega)]
    show (rowOf v P c s).length :: decr n = n :: decr n
    congr 1
    unfold rowOf
    rw [List.length_map, List.length_range']
    omega

theorem detLe_detQ (B : ℕ) : ∀ (fuel acc : ℕ) (mus : List ℕ) (rows : List (List ℕ)),
    detLe B fuel acc mus rows = (Nat.blt 0 (acc * (detQ fuel mus rows).2) &&
      Nat.ble (detQ fuel mus rows).1 (B * (acc * (detQ fuel mus rows).2)))
  | 0, acc, _, _ => by
    show false = (Nat.blt 0 (acc * 0) && _)
    rw [Nat.mul_zero]
    rfl
  | _ + 1, acc, [], _ => by
    show false = (Nat.blt 0 (acc * 0) && _)
    rw [Nat.mul_zero]
    rfl
  | _ + 1, acc, _ :: _, [] => by
    show false = (Nat.blt 0 (acc * 0) && _)
    rw [Nat.mul_zero]
    rfl
  | fuel + 1, acc, m0 :: [], c :: rs => by
    show (bif Nat.beq (Nat.add m0 (sumL c)) 0 then Nat.blt 0 acc
      else (Nat.blt 0 acc && Nat.ble m0 (Nat.mul B acc))) =
      (Nat.blt 0 (acc * (bif Nat.beq (Nat.add m0 (sumL c)) 0 then (0, 1) else (m0, 1)).2) &&
        Nat.ble (bif Nat.beq (Nat.add m0 (sumL c)) 0 then (0, 1) else (m0, 1)).1
          (B * (acc * (bif Nat.beq (Nat.add m0 (sumL c)) 0 then (0, 1) else (m0, 1)).2)))
    cases Nat.beq (Nat.add m0 (sumL c)) 0 with
    | true =>
      show Nat.blt 0 acc = (Nat.blt 0 (acc * 1) && Nat.ble 0 (B * (acc * 1)))
      rw [Nat.mul_one, Nat.ble_eq_true_of_le (Nat.zero_le _), Bool.and_true]
    | false =>
      show (Nat.blt 0 acc && Nat.ble m0 (B * acc)) =
        (Nat.blt 0 (acc * 1) && Nat.ble m0 (B * (acc * 1)))
      rw [Nat.mul_one]
  | fuel + 1, acc, m0 :: m1 :: ms, c :: rs => by
    have ih := detLe_detQ B fuel
      (acc * (m0 + sumL c) ^ ((m1 :: ms).length - 1))
      (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)
    show (bif Nat.beq (Nat.add m0 (sumL c)) 0 then Nat.blt 0 acc
      else detLe B fuel (acc * (m0 + sumL c) ^ ((m1 :: ms).length - 1))
        (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)) =
      (Nat.blt 0 (acc * (bif Nat.beq (Nat.add m0 (sumL c)) 0 then (0, 1) else
          ((detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)).1,
           (detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)).2 *
             (m0 + sumL c) ^ ((m1 :: ms).length - 1))).2) &&
        Nat.ble (bif Nat.beq (Nat.add m0 (sumL c)) 0 then (0, 1) else
          ((detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)).1,
           (detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)).2 *
             (m0 + sumL c) ^ ((m1 :: ms).length - 1))).1
          (B * (acc * (bif Nat.beq (Nat.add m0 (sumL c)) 0 then (0, 1) else
          ((detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)).1,
           (detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)).2 *
             (m0 + sumL c) ^ ((m1 :: ms).length - 1))).2)))
    cases Nat.beq (Nat.add m0 (sumL c)) 0 with
    | true =>
      show Nat.blt 0 acc = (Nat.blt 0 (acc * 1) && Nat.ble 0 (B * (acc * 1)))
      rw [Nat.mul_one, Nat.ble_eq_true_of_le (Nat.zero_le _), Bool.and_true]
    | false =>
      rw [ih]
      show _ = (Nat.blt 0 (acc * ((detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c)
          (elimRows (m0 + sumL c) c rs)).2 * (m0 + sumL c) ^ ((m1 :: ms).length - 1))) &&
        Nat.ble (detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)).1
          (B * (acc * ((detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c)
            (elimRows (m0 + sumL c) c rs)).2 * (m0 + sumL c) ^ ((m1 :: ms).length - 1)))))
      rw [Nat.mul_assoc, Nat.mul_comm ((m0 + sumL c) ^ ((m1 :: ms).length - 1))]
      rfl

theorem range_last (n : ℕ) (h : 0 < n) : List.range n = List.range (n - 1) ++ [n - 1] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [List.range_succ]
  rfl

theorem range_first (n : ℕ) (h : 0 < n) : List.range n = 0 :: List.range' 1 (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [List.range_eq_range', List.range'_succ]
  rfl

theorem leaf_tau {C : Cls} (hwf : WF C) (hw2 : WF2 C) (B c : ℕ) :
    resOf (stepBits C.v B [] (stW C.v B C.P c (fpL C.v C.pairs) 0 St.start)) = tauLe C B c := by
  have hv := hwf.vgt
  have h1 := path_state hwf hw2 B c C.P (le_refl _)
  rw [Nat.sub_self, Nat.shiftRight_zero,
    getD_nil_of_le (by rw [hwf.plen] : C.pairs.length ≤ C.P)] at h1
  have hrows : rowsOf C.v C.P c =
      rowOf C.v C.P c 0 :: (List.range' 1 (C.v - 1)).map (rowOf C.v C.P c) := by
    unfold rowsOf
    rw [range_first C.v (by omega), List.map_cons]
  have hlast : rowOf C.v C.P c (C.v - 1) = [] := by
    unfold rowOf
    rw [Nat.sub_self]
    rfl
  have h2 : stepBits C.v B [] (stW C.v B C.P c (fpL C.v C.pairs) 0 St.start) =
      stF C.v B (rowsOf C.v C.P c) St.start := by
    rw [h1]
    unfold rowsOf
    rw [range_last C.v (by omega), List.map_append]
    show _ = List.foldl _ _ _
    rw [List.foldl_append, List.map_cons, hlast]
    rfl
  rw [h2, hrows]
  show resOf (stF C.v B ((List.range' 1 (C.v - 1)).map (rowOf C.v C.P c))
    (St.run C.v 1 1 (rowOf C.v C.P c 0) (zeros (C.v - 1)))) = _
  rw [fin_fold C.v B _ _ (fun h => by cases h)]
  show detLe B C.v 1 (rowOf C.v C.P c 0)
    (mixRows 1 ((List.range' 1 (C.v - 1)).map (rowOf C.v C.P c)) (zeros (C.v - 1))) = _
  rw [mix_zeros (C.v - 1) _ (rows_len C.v C.P c (C.v - 1) 1 (by omega)), detLe_detQ]
  unfold tauLe
  rw [hrows, Nat.one_mul]
  rfl

theorem certStep_stop {C : Cls} (hwf : WF C) {p b c : ℕ} {certs r : List ℕ} (h : Pre C p b c)
    (hs : certStep C p b certs = Step.stop r) : SymLt C c := by
  cases certs with
  | nil => cases hs
  | cons c' cs =>
    have hs' : (bif Nat.beq (Nat.mod c' 4096) 0 then
        (bif symCheck C (expd 16 (Nat.div c' 4096) idp) p b then Step.stop cs else Step.fail)
        else Step.cont (Nat.sub c' 1 :: cs)) = Step.stop r := hs
    cases hm : Nat.beq (Nat.mod c' 4096) 0 with
    | false => rw [hm] at hs'; cases hs'
    | true =>
      rw [hm] at hs'
      cases hsym : symCheck C (expd 16 (Nat.div c' 4096) idp) p b with
      | false => rw [hsym] at hs'; cases hs'
      | true => exact sym_lt hwf h hsym

theorem visitG_nil (C : Cls) (B : ℕ) (exc : List ℕ) (p b hr lr : ℕ) (st : St) (certs : List ℕ) :
    visitG C B exc [] p b hr lr st certs =
      nodeG C p b certs (fun certs' => bif leafG C B exc b st then some certs' else none) := rfl

theorem visitG_cons (C : Cls) (B : ℕ) (exc : List ℕ) (e : ℕ) (rest : List ℕ) (p b hr lr : ℕ)
    (st : St) (certs : List ℕ) :
    visitG C B exc (e :: rest) p b hr lr st certs =
      nodeG C p b certs (kids
        (Nat.beq (fld lr (Nat.mod e 64)) 0 || Nat.beq (fld lr (Nat.mod (Nat.shiftRight e 6) 64)) 0)
        (Nat.beq (fld hr (Nat.mod e 64)) 0 || Nat.beq (fld hr (Nat.mod (Nat.shiftRight e 6) 64)) 0)
        (fun cs => visitG C B exc rest (Nat.add p 1) (Nat.mul 2 b) hr
          (Nat.sub lr (Nat.add (Nat.shiftLeft 1 (Nat.mod e 64))
            (Nat.shiftLeft 1 (Nat.mod (Nat.shiftRight e 6) 64))))
          (stepE C.v B (Nat.mul 2 b) e st) cs)
        (fun cs => visitG C B exc rest (Nat.add p 1) (Nat.add (Nat.mul 2 b) 1)
          (Nat.sub hr (Nat.add (Nat.shiftLeft 1 (Nat.mod e 64))
            (Nat.shiftLeft 1 (Nat.mod (Nat.shiftRight e 6) 64))))
          lr (stepE C.v B (Nat.add (Nat.mul 2 b) 1) e st) cs)) := rfl

theorem nodeG_some {C : Cls} {p b : ℕ} {certs certs' : List ℕ}
    {k : List ℕ → Option (List ℕ)} (h : nodeG C p b certs k = some certs') :
    (∃ r, certStep C p b certs = Step.stop r) ∨
      ∃ certs1, certStep C p b certs = Step.cont certs1 ∧ k certs1 = some certs' := by
  unfold nodeG at h
  cases hn : certStep C p b certs with
  | stop r => exact Or.inl ⟨r, rfl⟩
  | fail => rw [hn] at h; cases h
  | cont c1 =>
    rw [hn] at h
    exact Or.inr ⟨c1, rfl, h⟩

theorem kids_some {dl dh : Bool} {k0 k1 : List ℕ → Option (List ℕ)} {certs certs' : List ℕ}
    (h : kids dl dh k0 k1 certs = some certs') :
    ∃ c1, (bif dl then some certs else k0 certs) = some c1 ∧
      (bif dh then some c1 else k1 c1) = some certs' := by
  unfold kids at h
  cases h0 : (bif dl then some certs else k0 certs) with
  | none => rw [h0] at h; cases h
  | some c1 =>
    rw [h0] at h
    exact ⟨c1, rfl, h⟩

theorem visitG_sound {C : Cls} (hwf : WF C) (hw2 : WF2 C) {B : ℕ} {exc : List ℕ} :
    ∀ (ps : List (ℕ × ℕ)) (p b hr lr : ℕ) (st : St) (certs certs' : List ℕ),
      visitG C B exc (fpL C.v ps) p b hr lr st certs = some certs' →
      C.pairs.drop p = ps → p + ps.length = C.P → RoomH C p b hr → RoomL C p b lr →
      st = stW C.v B p b (fpL C.v C.pairs) 0 St.start →
      ∀ c, c >>> (C.P - p) = b → Closed C B exc c := by
  intro ps
  induction ps with
  | nil =>
    intro p b hr lr st certs certs' hv hdrop hlen hH hL hst c hpre
    have hpP : p = C.P := by simpa using hlen
    have hpr : Pre C p b c := ⟨by omega, hpre⟩
    rw [show fpL C.v [] = [] from rfl, visitG_nil] at hv
    rcases nodeG_some hv with ⟨r, hn⟩ | ⟨certs1, hn, hk⟩
    · exact Or.inr (Or.inl (certStep_stop hwf hpr hn))
    · cases hl : leafG C B exc b st with
      | false =>
        have hk' : (bif leafG C B exc b st then some certs1 else none) = some certs' := hk
        rw [hl] at hk'
        cases hk'
      | true =>
        have hcb : c = b := by
          rw [← hpre, hpP, Nat.sub_self]; rfl
        have hl' : (resOf (stepBits C.v B [] st) || exc.contains b) = true := hl
        rw [hst, hpP, ← hcb, leaf_tau hwf hw2] at hl'
        exact Or.inr (Or.inr hl')
  | cons ij rest ih =>
    obtain ⟨i, j⟩ := ij
    intro p b hr lr st certs certs' hv hdrop hlen hH hL hst c hpre
    have hlen' : p + 1 + rest.length = C.P := by
      simp only [List.length_cons] at hlen; omega
    have hpP : p < C.P := by omega
    have hpr : Pre C p b c := ⟨by omega, hpre⟩
    have hpl : p < C.pairs.length := by rw [hwf.plen]; exact hpP
    have hdg := drop_getD (0, 0) C.pairs p hpl
    rw [hdrop] at hdg
    injection hdg with hg1 hg2
    have hpair : C.pairs.getD p (0, 0) = (i, j) := hg1.symm
    have hdrop' : C.pairs.drop (p + 1) = rest := hg2.symm
    obtain ⟨hij, hjv, hci, hcj⟩ := pair_facts hwf hpP hpair
    have hv16 := hwf.vlt
    have hi16 : i < 16 := by omega
    have hj16 : j < 16 := by omega
    rw [show fpL C.v ((i, j) :: rest) = enc C.v i j :: fpL C.v rest from rfl, visitG_cons] at hv
    rcases nodeG_some hv with ⟨r, hn⟩ | ⟨certs1, hn, hk⟩
    · exact Or.inr (Or.inl (certStep_stop hwf hpr hn))
    · obtain ⟨c1, h0, h1⟩ := kids_some hk
      rw [enc_i C.v i j hi16, enc_j C.v i j hi16 hj16] at h0 h1
      have hd : c >>> (C.P - (p + 1)) = 2 * b ∨ c >>> (C.P - (p + 1)) = 2 * b + 1 := by
        have e : C.P - p = (C.P - (p + 1)) + 1 := by omega
        rw [e, Nat.shiftRight_succ] at hpre
        omega
      have hfd : (fpL C.v C.pairs).drop (p - 0) = enc C.v i j :: fpL C.v rest := by
        rw [Nat.sub_zero, fpL_drop, hdrop]
        rfl
      have hst0 : stepE C.v B (2 * b) (enc C.v i j) st =
          stW C.v B (p + 1) (2 * b) (fpL C.v C.pairs) 0 St.start := by
        have := stW_succ C.v B p b 0 (enc C.v i j) (fpL C.v rest) (by omega) (fpL C.v C.pairs) 0
          St.start (Nat.zero_le _) hfd
        simp only [Nat.add_zero] at this
        rw [hst, this]
      have hst1 : stepE C.v B (2 * b + 1) (enc C.v i j) st =
          stW C.v B (p + 1) (2 * b + 1) (fpL C.v C.pairs) 0 St.start := by
        rw [hst, stW_succ C.v B p b 1 (enc C.v i j) (fpL C.v rest) (by omega) (fpL C.v C.pairs) 0
          St.start (Nat.zero_le _) hfd]
      rcases hd with hd | hd
      · cases hdl : (Nat.beq (fld lr (4 * i)) 0 || Nat.beq (fld lr (4 * j)) 0) with
        | true =>
          obtain ⟨k, hk⟩ := dead_non hwf hpP hpair hL hdl
          exact Or.inl ⟨k, over_bad hwf ⟨by omega, hd⟩ hk⟩
        | false =>
          rw [hdl] at h0
          have h0' : visitG C B exc (fpL C.v rest) (p + 1) (2 * b) hr
              (lr - (1 <<< (4 * i) + 1 <<< (4 * j)))
              (stepE C.v B (2 * b) (enc C.v i j) st) certs1 = some c1 := h0
          exact ih (p + 1) (2 * b) _ _ _ certs1 c1 h0' hdrop' hlen'
            (roomH_non hwf hpP hpair hH) (roomL_non hwf hpP hpair hL hdl) hst0 c hd
      · cases hdh : (Nat.beq (fld hr (4 * i)) 0 || Nat.beq (fld hr (4 * j)) 0) with
        | true =>
          obtain ⟨k, hk⟩ := dead_edge hwf hpP hpair hH hdh
          exact Or.inl ⟨k, over_bad hwf ⟨by omega, hd⟩ hk⟩
        | false =>
          rw [hdh] at h1
          have h1' : visitG C B exc (fpL C.v rest) (p + 1) (2 * b + 1)
              (hr - (1 <<< (4 * i) + 1 <<< (4 * j))) lr
              (stepE C.v B (2 * b + 1) (enc C.v i j) st) c1 = some certs' := h1
          exact ih (p + 1) (2 * b + 1) _ _ _ c1 certs' h1' hdrop' hlen'
            (roomH_edge hwf hpP hpair hH hdh) (roomL_edge hwf hpP hpair hL) hst1 c hd

theorem getD_mem_or {l : List ℕ} {d : ℕ} : ∀ {k : ℕ}, l.getD k d ∈ l ∨ l.getD k d = d := by
  induction l with
  | nil => intro k; right; rfl
  | cons a l ih =>
    intro k
    cases k with
    | zero => left; exact List.mem_cons_self
    | succ k =>
      rw [List.getD_cons_succ]
      rcases ih (k := k) with h | h
      · left; exact List.mem_cons_of_mem _ h
      · right; exact h

theorem visitRoot_sound {C : Cls} (hwf : WF C) (hw2 : WF2 C) (h16 : ∀ k, C.degs.getD k 0 < 16)
    {B : ℕ} {exc : List ℕ} {p b : ℕ} {certs certs' : List ℕ} (hp : p ≤ C.P)
    (hv : visitRoot C B exc (fpL C.v C.pairs) p b certs = some certs') :
    ∀ c, c >>> (C.P - p) = b → Closed C B exc c := by
  intro c hpre
  have hv' : (bif (List.range C.v).any (fun i => ovr C p b i) then some certs
      else visitG C B exc ((fpL C.v C.pairs).drop p) p b (packL (roomH C p b))
        (packL (roomL C p b)) (stW C.v B p b (fpL C.v C.pairs) 0 St.start) certs) =
      some certs' := hv
  cases ha : (List.range C.v).any (fun i => ovr C p b i) with
  | true =>
    obtain ⟨k, _, hk⟩ := List.any_eq_true.mp ha
    exact Or.inl ⟨k, over_bad hwf ⟨hp, hpre⟩ hk⟩
  | false =>
    rw [ha, fpL_drop] at hv'
    refine visitG_sound hwf hw2 (C.pairs.drop p) p b _ _ _ certs certs' hv' rfl ?_ ?_ ?_ rfl c hpre
    · rw [List.length_drop, hwf.plen]
      omega
    · refine ⟨fun k => C.degs.getD k 0 - ones p b (C.inc.getD k []), fun k => ?_, rfl,
        fun k _ => ?_⟩
      · have := h16 k
        show C.degs.getD k 0 - ones p b (C.inc.getD k []) < 16
        omega
      · show C.degs.getD k 0 ≤ C.degs.getD k 0 - ones p b (C.inc.getD k []) +
          ones p b (C.inc.getD k [])
        omega
    · have hv16 := hwf.vlt
      refine ⟨fun k => C.v - 1 - C.degs.getD k 0 -
        (decd p (C.inc.getD k []) - ones p b (C.inc.getD k [])), fun k => ?_, rfl, fun k _ => ?_⟩
      · show C.v - 1 - C.degs.getD k 0 -
          (decd p (C.inc.getD k []) - ones p b (C.inc.getD k [])) < 16
        omega
      · have := ones_le_decd p b (C.inc.getD k [])
        show C.v - 1 - C.degs.getD k 0 + ones p b (C.inc.getD k []) ≤
          C.v - 1 - C.degs.getD k 0 - (decd p (C.inc.getD k []) - ones p b (C.inc.getD k [])) +
            decd p (C.inc.getD k [])
        omega

def Cov (C : Cls) (B : ℕ) (exc : List ℕ) (lo hi : ℕ) : Prop :=
  ∀ c, lo ≤ c → c < hi → Closed C B exc c

theorem runG_cov {C : Cls} (hwf : WF C) (hw2 : WF2 C) (h16 : ∀ k, C.degs.getD k 0 < 16)
    {B : ℕ} {exc : List ℕ} : ∀ (roots certs : List ℕ) (nxt hi : ℕ),
      runG C B exc (fpL C.v C.pairs) roots certs nxt = hi → Cov C B exc nxt hi
  | [], certs, nxt, hi, h => by
    have h' : (bif certs.isEmpty then nxt else 0) = hi := h
    intro c h1 h2
    cases he : certs.isEmpty with
    | true =>
      rw [he] at h'
      have h3 : nxt = hi := h'
      omega
    | false =>
      rw [he] at h'
      have h3 : 0 = hi := h'
      omega
  | r :: rest, certs, nxt, hi, h => by
    have h' : (bif Nat.ble (Nat.log2 r) C.P &&
        Nat.beq ((r - 2 ^ Nat.log2 r) <<< (C.P - Nat.log2 r)) nxt then
        match visitRoot C B exc (fpL C.v C.pairs) (Nat.log2 r) (r - 2 ^ Nat.log2 r) certs with
        | some c1 => runG C B exc (fpL C.v C.pairs) rest c1
            ((r - 2 ^ Nat.log2 r + 1) <<< (C.P - Nat.log2 r))
        | none => 0
        else 0) = hi := h
    intro c h1 h2
    cases hg : (Nat.ble (Nat.log2 r) C.P &&
        Nat.beq ((r - 2 ^ Nat.log2 r) <<< (C.P - Nat.log2 r)) nxt) with
    | false =>
      rw [hg] at h'
      rw [← h'] at h2
      exact absurd h2 (by show ¬c < 0; omega)
    | true =>
      rw [hg] at h'
      simp only [cond_true] at h'
      rw [Bool.and_eq_true] at hg
      have hpP : Nat.log2 r ≤ C.P := Nat.le_of_ble_eq_true hg.1
      have hlo : (r - 2 ^ Nat.log2 r) <<< (C.P - Nat.log2 r) = nxt := Nat.eq_of_beq_eq_true hg.2
      cases hv : visitRoot C B exc (fpL C.v C.pairs) (Nat.log2 r) (r - 2 ^ Nat.log2 r) certs with
      | none =>
        rw [hv] at h'
        rw [← h'] at h2
        exact absurd h2 (by show ¬c < 0; omega)
      | some c1 =>
        rw [hv] at h'
        simp only at h'
        by_cases hlt : c < (r - 2 ^ Nat.log2 r + 1) <<< (C.P - Nat.log2 r)
        · refine visitRoot_sound hwf hw2 h16 hpP hv c ?_
          rw [Nat.shiftRight_eq_div_pow]
          rw [Nat.shiftLeft_eq] at hlo hlt
          exact Nat.div_eq_of_lt_le (by omega) hlt
        · exact runG_cov hwf hw2 h16 rest c1 _ hi h' c (not_lt.mp hlt) h2

theorem ckG_cov {C : Cls} (hwf : WF C) (hw2 : wf2 C = true) {B : ℕ} {exc : List ℕ}
    {lo hi : ℕ} {roots certs : List ℕ} (h : ckG C B exc lo roots certs = hi) :
    Cov C B exc lo hi := by
  have h' : (bif C.degs.all (fun d => Nat.blt d 16) then
      runG C B exc (fpL C.v C.pairs) roots certs lo else 0) = hi := h
  cases ha : C.degs.all (fun d => Nat.blt d 16) with
  | false =>
    rw [ha] at h'
    intro c _ h2
    rw [← h'] at h2
    exact absurd h2 (by show ¬c < 0; omega)
  | true =>
    rw [ha] at h'
    have h16 : ∀ k, C.degs.getD k 0 < 16 := by
      intro k
      rcases getD_mem_or (l := C.degs) (d := 0) (k := k) with hm | hm
      · exact lt_of_blt (List.all_eq_true.mp ha _ hm)
      · rw [hm]; norm_num
    exact runG_cov hwf (WF2.of_wf2 hw2) h16 roots certs lo hi h'

theorem Cov.trans {C : Cls} {B : ℕ} {exc : List ℕ} {a b c : ℕ} (h1 : Cov C B exc a b)
    (h2 : Cov C B exc b c) : Cov C B exc a c := by
  intro x hx1 hx2
  by_cases h : x < b
  · exact h1 x hx1 h
  · exact h2 x (not_lt.mp h) hx2

theorem Cov.closed {C : Cls} {B : ℕ} {exc : List ℕ} (h : Cov C B exc 0 (2 ^ C.P)) :
    ∀ c, c < 2 ^ C.P → Closed C B exc c :=
  fun c hc => h c (Nat.zero_le c) hc

theorem cv {C : Cls} (hw : (wf C && wf2 C) = true) {B : ℕ} {exc : List ℕ} {lo hi top : ℕ}
    {roots certs : List ℕ} (h : ckG C B exc lo roots certs = hi) (h2 : Cov C B exc hi top) :
    Cov C B exc lo top := by
  rw [Bool.and_eq_true] at hw
  exact (ckG_cov (WF.of_wf hw.1) hw.2 h).trans h2

theorem ce {C : Cls} (hw : (wf C && wf2 C) = true) {B : ℕ} {exc : List ℕ} {lo hi : ℕ}
    {roots certs : List ℕ} (h : ckG C B exc lo roots certs = hi) : Cov C B exc lo hi := by
  rw [Bool.and_eq_true] at hw
  exact ckG_cov (WF.of_wf hw.1) hw.2 h

theorem wf_left {C : Cls} (hw : (wf C && wf2 C) = true) : wf C = true := by
  rw [Bool.and_eq_true] at hw
  exact hw.1

end A340708F.Enum

namespace A340708F

open Finset

def SBH (L : List (ℕ × ℕ)) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (w : V → V → ℕ) (A : Finset V) (g : V), (∀ a b, w a b = w b a) → (∀ a ∈ A, ∀ b ∈ A, a ≠ b → w a b ≤ 1) → g ∈ A → ∀ p ∈ (L : List (ℕ × ℕ)), A.val.map (fun a => ∑ c ∈ A.erase a, w a c) = (Nat.digits 10 p.1 : Multiset ℕ) → Matrix.det (fun a b : V => if a ∈ A.erase g ∧ b ∈ A.erase g then (if a = b then ((∑ c ∈ A.erase a, w a c : ℕ) : ℤ) else -(w a b : ℤ)) else if a = b then 1 else 0) ≤ (p.2 : ℤ)

theorem sbh_nil : SBH [] := by
  intro V _ _ w A g hw hs hg p hp hd
  exact absurd hp List.not_mem_nil

theorem sbh_cons {d : List ℕ} {s n : ℕ} {l : List (ℕ × ℕ)}
    (h : ∀ (V : Type) [Fintype V] [DecidableEq V] (w : V → V → ℕ) (A : Finset V) (g : V),
      Symm w → Simple w A → g ∈ A → degs w A = (d : Multiset ℕ) → tau w A g ≤ (s : ℤ))
    (hn : Nat.digits 10 n = d) (ht : SBH l) : SBH ((n, s) :: l) := by
  intro V _ _ w A g hw hs hg p hp hd
  rcases List.mem_cons.mp hp with rfl | hp
  · subst hn
    exact h V w A g hw hs hg hd
  · exact ht V w A g hw hs hg p hp hd

theorem SBH.append {L1 L2 : List (ℕ × ℕ)} (h1 : SBH L1) (h2 : SBH L2) : SBH (L1 ++ L2) := by
  intro V _ _ w A g hw hs hg p hp hd
  rcases List.mem_append.mp hp with hp | hp
  · exact h1 V w A g hw hs hg p hp hd
  · exact h2 V w A g hw hs hg p hp hd

end A340708F

namespace A340708F
open Finset
namespace Enum
namespace G44444333333
def cls : Cls := mkCls 11 [3,3,3,3,3,3,4,4,4,4,4]
def K := ckG cls 21952 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [256,514,1030,131968,263938,527878,16892128,16892129,8446065,16892132,16892133,8446067,2111517,1055759,263940,527882,8446128,33784516,135138068] [483345,483339,344068,483329,274447,344079,344065,344065,344077,344065,344082,344066,344077,344065,622613,688129,483329,274437,483329,344069,483329,344066,622609,622598,344068,483332,344079,344066,124076041,622621,483329,344068,483329,483338,622599,692236,622593,274438,483358,483353,622593,688129,274436,274434,622623,45489598491,622593,622609,622603,622609,622609,692225,622593,483329,274436,274433,483329,622605,483330,483334,622599,692225,622593,622609,688129,692236,622593,483329,344065,88354822,344074,483339,622593,344069,622611,124076034,483329,692225,622593,88354820,274434,344069,622629,688129,344069,124006401,483329,204807,274438,36290297857,36290297864,344067,344065,344065,36290297868,344068,344065,36290297870,344071,344066,9299729448977,36290297866,274437,274433,159588353,344067,344065,159588363,344066,344066,344072,344065,344066,159588358,159588358,344068,344084,344066,159588372,344070,344067,159588381,344068,344065,159588360,692233,274438,123936769,344070,344065,344065,344093,344065,31763669000,123936797,344068,344065,123936778,274449,40926126081,344069,344065,344066,40926126097,40926126086,344068,40926126084,344079,344066,10477124132873,344096,344065,10477124132867,40926126106,344068,344065,40926126090,40926126090,692241,274437,274433,344069,344065,344066,344082,344065,344065,344089,344065,344111,344066,344104,344065,344130,344067,344114,344066,344126,344065,692247,274436,274433,274433,344067,344065,344065,344121,692262,344069,692292,344068,344065,692244,344083,692308,344067,344066,692240,344078,344065,692240,274447,274565,274435,692455,274436,274434,692504,274435,274434,274433,692234,692325,692237,692261,692250,692280,692236,274446,274433,692523,274435,274433,274434,692242,692245,692234,692275,692244,692251,692236,692252,692245,274442,274433,274433,692267,692250,692236,692255,692245,692235,344081,88354822,344074,344091,344096,344099,692258,88354819,274435,344069,344085,692271,344069,692238,692238,88354829,274434,344069,692263,344069,692249,692240,692235,88354827,274433,344069,692236,692248,622593,688129,483329,204806,483329,274437,483329,2684424941600769,622593,622598,344068,622593,2665651102679049,622611,483329,483338,622599,687212794462994439,2684424941600773,344067,344066,159727629,10412662849546,40926265353,40926265354,10412662849548,10412662849540,622593,483329,2684424941600769,274435,483329,274434,177414145,344067,483329,344065,159657985,483362,483338,344082,483376,483338,483337,177414156,344069,11645355237413,177414217,344068,344065,124076047,177414159,177414170,483338,344068,483329,622607,274438,483358,483458,483348,483344,483334,483337,483366,622593,274434,274435,622593,483346,622609,622603,622609,622609,622661,483329,622605,483330,483334,622599,483335,483343,622593,622609,622620,483329,274436,274434,622674,622734,622636,622600,622623,274442,274434,274434,159658068,159658008,159658016,159658012,124006403,124006417,124006414,124006415,124006434,40926195734,40926195722,40926195747,40926195775,622818,483329,274436,274433,483329,483343,622602,483356,483337,622609,622613,483329,344065,88354822,344074,159727634,483330,483351,622593,344069,622603,622610,124076034,622593,124076043,622602,483329,88354818,274436,344069,483338,483348,344069,159657985,159658006,483337,344069,124076088,124076041,124076033,124076050,124076041,483335,622593,88354820,274434,344069,622628,622607,622609,344069,124006401,483329,692225,622593,204805,274438,483348,274450,274435,159588353,159588373,483329,159588368,483330,692225,274436,274434,692311,274435,274434,274433,124006411,692275,483329,274436,274433,483329,483347,692232,692240,483331,88285210,88285185,31763668998,483345,88285188,483329,483342,88285200,483339,88285189,483346,274438,483339,40890474509,40890474498,10477124132871,40890474516,40890474498,10477124132870,483342,40890474500,483329,40890474504,483330,483334,40890474503,40890474506,483339,40890474502,483337,40890474501,483352,692225,274438,45489598591,45489598478,692675,274437,274433,692239,692234,124006417,692244,124006401,692245,159719441,692225,692245,692275,692244,692251,692236,692275,692234,692253,692275,692246,692265,692238,692238,483338,274437,483329,483347,159719437,483330,483334,159719431,692225,692262,692250,692236,483338,692244,483331,483375,483351,692225,483346,692225,692265,483329,692252,692255,692258,692249,692240,692235,483335,274438,483366,692225,274435,274435,483352,274436,274434,124006446,692232,483329,622593,688129,204805,204802,274436,274434,622606,622622,622608,274443,274434,274434,177414145,177414191,177414180,177414183,622593,274437,274433,123936769,622605,123936770,622593,123936779,622602,274434,274433,45489528833,45489528851,45489528841,45489528867,622599,274436,274433,274433,622617,622607,622609,88285187,274438,88285190,88285186,622636,88285190,88285187,11645354254348,40890474509,40890474513,622630,88285188,88285185,622600,88285203,622633,88285189,622608,88285198,622601,622597,622614,274436,274434,45453877251,45453877292,45453877249,159657985,159657996,159658008,45453877267,31762685955,31762685964,10477123149847,10477123149834,45453877292,11645354254351,45453877320,45453877250,2983556564656130,45453877314,45453877249,45453877270,45453877343,45453877311,45453877299,45453877273,45453877264,45453877259,622599,274438,31763668999,31763668994,31763669004,10477124132887,10477124132874,31763668998,622632,31763668997,31763668992,31763668993,31763669002,622602,31763669010,622670,31763668997,622603,622610,31763668994,622593,31763669003,622602,31763668998,622600,31763668994,622593,31763669003,622602,31763668993,274435,274435,11645355237379,11645355237390,176496669,11645355237377,11645355237414,11645355237377,159657985,11645355237377,159657995,159657999,159658001,11645355237381,11645355237376,11645355237377,11645355237409,11645355237555,11645355237475,11645355237432,11645355237385,11645355237411,11645355237388,11645355237390,11645355237385,11645355237411,11645355237383,622593,274437,274433,335877,622600,177545245,622593,124067851,622602,45489659943,622609,622613,622623,622603,622610,622597,622614,622794,622608,622641,622628,622607,622609,622606,622597,622614,622670,622612,622607,622609,622604,622616,622606,274438,622608,622621,622597,274439,274436,622679,274436,274434,622629,622613,622607,274437,274433,622609,622607,622616,692225,622593,483329,204805,204801,483329,274436,274433,483329,622615,692225,622593,88285196,483329,274437,483329,88285188,483329,622621,483330,622593,483339,622602,483340,45453877256,45453877264,483331,622599,622612,622607,622609,483329,692225,622593,88285189,622607,688129,622611,692225,622593,483339,274438,622610,483330,622593,483355,177483784,622593,622608,622613,622607,483329,692225,622593,274436,274434,692245,622593,622603,688129,692249,622593,688129,622606,692225,622593,483329,344065,204806,344065,344080,483346,622593,344069,622611,124076034,622593,483334,87302169,483346,177414145,344069,11654481059842,483338,344069,124076068,177414152,483329,622609,87302155,622611,31762685954,622593,45452894216,11645354254372,11645354254345,622599,344069,622619,622613,622607,344069,622604,622607,622616,622610,483334,692225,622593,204804,344065,204802,87302150,344069,692245,622593,622603,688129,344069,692244,622593,688129,622606,692225,622593,692247,622593,87302151,87302148,692244,622593,688129,622606,692225,622593,123936769,692260,622593,688129,483329,274433,339969,70459398,344065,88354822,135190,141623297,204806,204801,159518721,274436,274433,274433,177414145,344069,2081668460711938,141623299,159518726,177414145,141623297,159518721,141623308,141623310,159518721,177414145,141623297,159518721,344069,141623307,159518730,141623297,177414145,159518721,141623297,274438,31744790530,344068,11645336358913,36326932482,141623313,344067,344065,344065,50074369476182014033922,344075,344065,36326932482,141623335,344068,344065,141623311,141623323,344070,344067,141623319,344067,344066,36326932528,141623297,159518721,274435,274434,274433,11576616882177,36309106690,344066,344065,36309106689,159518734,159518773,344068,344102,159518728,159518743,159518728,344075,344066,159518776,344069,159518746,159518738,344077,344067,159518774,344068,344065,159518744,141623297,159518721,274438,141623331,141623312,141623305,141623326,141623306,141623386,159518721,274434,274435,274433,36309106711,36309106702,36309106696,159518730,159518738,159518731,159518737,159518737,159518789,159518736,159518744,159518752,159518748,141623297,159518721,274437,274433,141623313,141623342,141623322,159518721,141623297,274434,274433,274435,141623308,141623338,141623319,40872579084,40872579089,40872579102,40872579089,40872579100,40872579084,40872579087,40872579089,141623297,159518721,141623297,344065,88354822,344074,141623307,141623305,159518733,141623297,344069,159518729,159518725,141623302,159518721,88354818,274436,344069,141623302,141623304,344080,40872579073,40872579109,141623305,344069,141623330,141623308,159518727,141623297,88354821,274433,344069,159518732,141623298,141623313,159518721,141623297,692225,204805,123867137,141623297,274436,274433,274433,195598478861929742338,141623308,141623304,123867146,141623297,344069,11649918500883,123867163,123867146,123867145,692236,141623297,344068,344065,31763599375,692239,141623307,123867137,141623297,274438,141623303,141623313,141623306,123867148,141623297,274435,274435,123867161,11649900675091,11649900675082,123867226,123867156,123867152,123867142,123867145,123867174,692225,141623297,274435,274434,274433,141623308,692235,141623311,692252,141623297,31745773579,31745773583,31745773574,31745773577,692225,692244,692251,692236,31745773578,141623297,123867137,141623297,344065,88354822,344074,141623306,123867137,344069,123867149,36326932488,123867149,141623297,123867137,692225,88354819,274435,344069,692265,123867137,344069,36309106689,31763599375,692232,36309106689,31763599363,123867143,141623297,123867137] = 247052156010496 := by decide +kernel
def c1 : K 247052156010496 [270276138,270276139,67569035,16892259,33784520,135138084,270276170,1081104684,2162209370,2162209371,540552343,67569043] [204802,40926056449,274437,274433,36291280897,40926056449,40926056454,344068,344065,9299730432009,9299730432007,40926056475,40926056458,40926056458,10412699615244,36291280900,344068,344065,10477124063241,10477124063240,10477124063242,36291280902,10477124063233,36291280897,40926056449,36291280897,274435,274433,11649882849281,344067,344065,344065,10477106237441,11649882849292,11649882849288,11649882849316,344069,2982379171938323,344177,344065,2982379171938313,11649882849382,344068,344065,11649882849333,11649882849313,344069,11649882849329,344067,344066,11649882849320,40926056449,274438,40926056921,274434,274435,274433,40926056466,40926056657,40926056471,40926056458,40926056483,40926056511,274436,274434,275004,274434,274434,10477106237642,10477106237585,10477106237450,10477106237475,10477106237503,274660,274434,274433,10477106237504,10477106237461,10477106237450,10477106237475,10477106237503,10477106237441,40926056669,274436,274433,274433,40926056463,40926056461,40926056455,40926056516,40926056478,344065,88354822,344074,40926056526,344069,10477124063266,10477124063233,10477124063243,10477124063245,10477124063239,40926056449,88354818,274436,344069,344127,10477106237441,10477106237480,344069,344190,40926056491,88354820,274434,344069,344163,10477106237441,40926056449,692225,141623297,204805,204801,204801,2984595910950914,274438,141623316,141623306,692314,141623297,141623308,692235,141623311,692252,141623297,141623321,141623342,141623322,692225,692264,692244,692251,692236,692252,692245,141623303,274435,274435,177483829,177483813,36309106702,36309106706,36309106708,11649900675102,11649900675087,11649900675108,692974,141623297,274435,274434,274433,692234,141623336,141623335,141623335,141623309,141623313,141623314,692225,692259,692256,141623304,274437,274433,141623328,141623334,141623311,141623327,177483777,177483793,177483797,141623303,177483796,141623507,692225,274435,274433,274434,692259,692241,36309106727,36309106705,36309106706,692225,692240,36309106696,692240,141623300,344065,88354822,141623312,141623329,141623318,141623303,344075,177483777,177483807,141623297,177483801,141623297,177483787,344075,36326932511,141623388,344069,141623311,141623313,141623315,692225,88354819,274435,344069,692267,344069,36309106689,692241,692242,36309106689,344075,692249,692244,141623300,88354821,274433,344069,692246,204804,274438,141623303,141623325,274435,274435,692322,141623297,274435,274434,274433,141623328,692237,692260,141623297,274437,274433,141623312,141623339,692225,274435,274433,274434,692241,692238,692262,36309106689,692235,141623303,141623310,88285188,88285185,141623315,88285191,88285186,9299730432023,141623308,88285194,141623319,88285189,141623306,274444,11649900675119,11649900675091,692794,141623297,274437,274433,692239,141623297,141623308,692235,141623311,141623316,141623303,141623317,141623342,692225,692246,692245,692275,692244,692251,692236,141623306,141623317,141623305,692237,692236,692275,141623297,141623310,692237,692255,141623297,692249,141623297,692235,274444,141623308,141623304,141623329,141623460,141623317,141623306,141623387,141623312,141623334,141623313,692225,274436,274434,692256,692260,692244,692252,692232,692252,692245,36309106708,692270,36309106689,692250,36309106689,36309106723,692225,692241,692245,36309106695,692312,692244,692265,692238,692238,692261,692255,692258,692249,692240,692235,692269,692236,692238,692257,692240,692235,692242,692248,141623297,274438,141623322,141623310,692232,274435,274435,692293,141623297,274437,274433,692245,141623297,692238,204801,204803,274435,274435,274526,274435,274433,177414145,177414157,177414175,177414195,274436,274434,36291280897,36291280922,36291280934,274434,274434,11649882849281,11649882849327,11649882849324,274435,274434,274433,274580,274433,274562,274433,274435,274598,274433,274434,274543,274433,274433,88285269,274438,88285190,88285213,88285186,88285235,88285185,88285208,88285187,88285247,88285186,88285207,88285185,88285230,88285220,88285203,88285218,274468,274433,45453877252,45453877273,9299478773762,45453877298,45453877296,45453877249,45453877282,45453877314,45453877308,45453877250,45453877280,45453877249,45453877275,45453877260,45453877335,45453877269,45453877307,45453877262,45453877262,274447,335879,9299730432001,9299730432005,335918,9299730432000,9299730432001,9299730432045,9299730432003,9299730432007,9299730432085,9299730432002,9299730432037,9299730432010,9299730432002,9299730432018,9299730432007,9299730432010,9299730432045,9299730432039,9299730432007,9299730432027,9299730432022,9299730432007,274442,274434,335876,2982379171938310,335913,2982379171938304,2982379171938305,2982379171938376,2982379171938315,2982379171938388,2982379171938314,2982379171938381,2982379171938306,2982379171938366,2982379171938317,2982379171938306,2982379171938338,2982379171938314,2982379171938399,2982379171938368,2982379171938318,2982379171938351,2982379171938338,274458,274433,335877,335912,336003,177545224,36324835336,11649916403723,336045,335975,36324835351,11649916403713,275019,335880,2982374642090009,336006,336025,275099,274435,335876,36324835351,335993,177545229,11649916403748,336029,177545251,36324835331,11649916403713,275398,274434,335877,335987,177545253,9295200583699,2982374642090023,275333,274433,335878,177545276,177545228,36324835340,11649916403713,275730,274501,274436,274521,274435,274505,274434,274529,274433,692303] = 247057256284160 := by decide +kernel
def c2 : K 247057256284160 [16892261,33784524,33784525,16892263,2111533,1055767,131971,65986,527896,4223176,67570832,135141666,270283334,2162266680,4324533362,4324533363,1081133341,540566671] [141623297,204804,204802,204801,274435,274434,274433,141623326,692239,141623316,274437,274433,141623323,141623303,177483809,141623297,177483787,141623383,692225,274435,274433,274434,692255,692245,692242,36309106689,141623303,88285187,88285185,274437,274433,88285188,692231,88285189,141623316,45453877279,141623297,141623335,692225,88285187,88285186,141623311,141623327,141623313,692239,88285189,141623317,88285189,692241,692242,141623297,274444,335878,335873,141623314,141623329,141623334,335875,335873,177483802,141623297,141623331,177483777,177483793,177483797,141623303,335876,335873,141623509,141623312,141623329,141623318,141623303,141623313,141623313,141623346,141623330,141623308,141623497,141623323,141623303,141623333,141623308,141623378,141623311,141623313,141623315,692225,274436,274434,335876,335873,692256,692241,335884,335873,36309106714,36309106705,36309106706,692225,692240,36309106696,692422,692245,692267,692270,692269,692242,692235,692313,692250,692240,692242,692235,692255,692244,141623300,274438,141623349,141623320,141623303,141623313,692231,274435,274435,692284,692242,141623297,274437,274433,692249,692243,141623297,692234,204807,204801,274437,274433,141623319,141623331,274434,274433,274435,177414145,177414159,177414168,141623297,274435,274433,274434,36309106751,36309106705,36309106707,141623297,88285186,274438,88285190,88285187,141623313,88285187,88285186,9299730432023,141623300,88285194,141623303,141623334,141623313,88285189,9299730432050,9299730432007,141623334,88285189,274446,274435,45453877250,141623315,45453877251,45453877250,141623333,141623313,141623334,141623313,141623308,141623329,141623311,45453877253,45453877260,45453877262,2982379171938346,141623360,45453877253,274448,274434,335875,335929,36309106703,177545236,36309106711,141624447,274438,141623312,141623331,141623316,141623305,274437,274436,141623306,141623344,141623320,141623311,274435,274435,36309106749,36309106695,36309106705,141623381,274437,274433,141623328,692225,204804,204801,204802,274435,274433,274434,692237,692263,692244,274439,274433,274433,36291280897,88285186,88285186,274436,274434,88285187,88285186,88285202,88285185,692239,45453877299,45453877262,692372,88285189,692251,692234,88285199,692240,692242,692235,692255,692244,88285192,274452,274433,335876,335874,692238,9299730432004,9299730432028,9299730432007,2982379171938341,692472,9299730432005,692250,692240,692242,9299730432001,692255,692244,9299730432009,692239,692242,9299730432001,9299730432007,692249,692234,9299730432018,692246,274438,177483838,692412,274435,274435,692274,692242,692248,692244,274445,274434,692245,692250,692249,692243,692244,692234,274440,274433,692246,692250,141623297,344065,204806,344065,344080,141623307,141623305,344076,141623334,344069,141623311,141623305,87302172,141623307,141623305,177414152,344069,177414198,141623297,344069,177414160,141623297,177414158,87302173,45452894249,344131,344123,344151,141623394,87302155,141623311,141623305,45452894213,45452894224,141623297,45452894222,344069,36326932531,36326932487,36326932497,141623376,344069,141623323,141623314,141623305,141623313,692225,204803,344065,204803,87302150,344069,344090,692265,692242,344069,692243,692244,87302181,87302148,692265,692242,36291280897,344069,692244,692243,36291280897,692234,692250,87302158,87302147,692243,692244,9299478773773,692244,692243,9299478773761,692234,344072,692241,692250,692260,692243,141623297,204805,344065,204801,87302150,344069,692268,141623297,692240,274433,339969,70459398,344065,88354822,692250,622593,688129,483328,135169,483329,10486034792449,622593,204801,274438,483391,483344,483329,483339,274442,274435,159588353,159588366,483330,159588381,483329,159588365,483330,483329,483339,159588362,274434,274435,274433,483342,483421,483347,483337,483329,483346,483337,274442,274434,10412663832578,10412663832623,10412663832612,10412663832586,10412663832583,274434,274434,274434,124006465,124006412,124006412,274580,274434,274433,124006446,124006424,124006402,124006418,124006414,483412,274436,274433,483329,483356,88285209,88285185,483341,483342,88285196,88285186,31763669004,88285226,88285185,31763669013,31763669002,31763668998,31763669001,483366,88285188,483329,483343,88285205,483348,88285189,483341,483351,88285189,31763669021,31763668993,31763669003,483336,274438,40890474503,40890474497,483352,483339,483334,483337,40890474502,40890474498,40890474514,10477124132875,10477124132901,10477124132874,40890474542,40890474498,40890474505,40890474505,10477124132867,10477124132880,10477124132874,10477124132870,483365,40890474500,483329,483338,40890474506,40890474514,40890474514,483330,483351,40890474502,40890474505,483330,40890474497,483350,40890474501,40890474507,10477124132886,10477124132865,10477124132875,10477124132877,10477124132871,483329,274437,274433,483356,483337,483343,2665650852003860,2665650852003870,2665650852003927,159719569,483537,483347,159719437,483330,483334,159719431,483335,483343,2665646573813793,483424,483350,483337,483375,483351,483351,483348,483346,483337,483377,483532,274437,2665651103662088,2665651103662092,2665651103662093,2665651103662133,2665651103662086,2665651103662102,2665651103662080,2665651103662089,2665651103662111,2665651103662120,2665651103662088,2665651103662081,2665651103662101,2665651103662112,2665651103662085,2665651103662119,2665651103662085,2665651103662081,2665651103662114,2665651103662081,2665651103662082,2665651103662110,2665651103662087,2665651103662086,2665651103662081,2665651103662111,2665651103662084,2665651103662081,2665651103662082,2665651103662081,2665651103662081,2665651103662090,2665651103662169,2665651103662122,2665651103662113,2665651103662090,2665651103662093,2665651103662117,2665651103662083,2665651103662087,2665651103662111,2665651103662090,2665651103662087,2665651103662082,274436,274434,40872779887,124006609,124006418,10412697387017,124006433,124006414,10477106438197,10477106438154,10412697387075,2385271108731011,10412697387252,687212789934129194,275296,274433,159719450,2683329759477776,9317480726571,124006529,124006415,124006406,124006409,159719426,124006421,2683329759477763,124006490,124006422,124006414,159719478,2683329759477823,9317480726587,484550,274437,483329,483348,483348,159719434,483356,483337,10412697387027,483374,483355,483329,483339,483345,483329,483339,483340,483366,483342,483329,483339,483342,483340,483347,483337,483329,483346,483337,483386,483343,483329,483339,483340,483343,483337,483329,483346,483337,483353,483330,483346,483342,483407,483560,274438,483350,483329,483346,483329,483364,274434,274436,483342,483353,483337,483329,483377,274435,274435,483356,483330,483400,274436,274434,124006464,124006410,124006401,124006424,483335] = 248018255216640 := by decide +kernel
def c3 : K 248018255216640 [33785417,16892709,8446355,2111589,1055795,263949,131975,263952,527906,4223256,16893028,135144232,270288466,1081153868,1081153869,540576935,67572117,270288472,1081153892] [622593,204803,204803,622593,274434,274435,622593,2665646557036556,622613,483329,622613,483330,622609,483331,622597,10412663832578,274434,274434,274434,159658033,124006409,124006412,124006422,40926195772,40926195720,10412680609843,10412680609817,622594,483329,274436,274433,483329,2684424942583809,88285188,622593,274437,622593,88285188,10412697387010,483329,682406687153389586,88285187,88285186,31763669001,622640,483329,88285188,483329,622613,483331,622597,687212794212319239,622611,483330,483337,622593,622614,483337,88285189,483352,622593,88285189,622617,622615,31763668994,622609,31763668995,622597,483329,2665651103662082,274436,274434,335876,159719425,10412697387010,2684424976138248,335923,159657985,10412697387015,159657989,2684424976138243,159658015,159657999,124006409,335876,159719425,10412697387010,124006432,10412697387011,335877,40926195713,10412697387024,40926195772,40926195741,40926195720,10412697387018,335879,159719425,687212794212319264,687212794212319276,687212794212319233,2385275386921003,2385275386920970,687212794212319235,623612,483329,274437,483329,335878,622593,622611,483331,622597,687212794463977479,687212794463977474,622593,483329,687212794463977473,622607,483330,622593,483339,687212794463977477,622596,483340,483337,483329,483346,483337,622599,622612,622607,622609,483329,2665651103662085,483335,483350,483349,483330,483353,483335,2665651103662123,2665651103662105,483330,622593,687212794463977479,2665651103662121,2665651103662105,622594,687212794463977474,687212794463977475,483329,274438,622610,483330,622593,483355,483337,483329,622593,622608,622613,622607,483329,274434,274436,483342,159658014,483330,483395,622593,274436,274434,622618,622603,622631,124006402,622593,622609,124006403,622602,483329,10486034792450,204803,204802,204802,274434,274434,274434,40674328605,40674328623,40674328601,40674328578,274435,274434,274433,159588353,31745908739,10412681658414,10412681658393,159588354,10412681658370,40674328578,274435,274433,40926126081,40674328577,40674328577,88285187,88285186,274436,274434,88285187,40674328578,88285202,124067843,40674328619,88285187,88285186,10477123149852,10477123149832,40674328586,40674328578,40674328577,40674328654,40674328578,88285189,88285240,2665651103662120,2665651103662124,2665651103662105,40674328579,40674328578,274437,274433,40890474500,124067843,8131517358123,40890474498,31762685954,40890474516,31762685955,40890474501,10412681658375,10412681658370,40890474499,40890474499,40890474515,10477123149827,40890474501,40890474508,175854699272611102722,10412681658370,40890474514,40890474682,40890474535,40890474598,40890474519,40890474503,40890474589,40890474534,40890474515,40890474514,40674328588,274436,274434,10477124132868,10477124132866,10477124132891,10477124132872,40674328586,10477124132866,10477124132865,40674328577,40674328577,10477124132883,10477124132865,10477124132875,40674328581,10477124132871,40674328578,10477124132868,40674328730,40674328578,10477124132869,10477124132955,10477124132872,2385275638579323,2385275638579218,10477124132871,10477124132914,10477124132872,10477124132868,2385275638579242,2385275638579218,2385275638579210,40674328578,40674328578,40674328577,274438,40674328604,40674328697,40674328578,274434,274436,274640,274435,10412681658432,10412681658420,10412681658401,10412681658373,10412681658380,40674328582,40674328578,622593,483329,10486034792449,344065,204806,344065,344080,483340,483329,159727626,483330,483329,10412699484186,483332,622593,10486034792450,483329,622610,483330,622593,10486034792450,87302158,483340,483329,40889491466,483330,483329,2665650852003866,483332,344069,483337,483348,483337,483329,483372,344069,483351,483330,483395,344069,124076086,124076042,124076033,124076056,483335,483356,483338,483329,622598,10486034792450,483329,204802,344065,204804,87302150,344069,483338,483355,344069,40889491475,483330,483390,344069,124076082,124076046,124076033,124076050,483336,483354,483342,483329,87302151,87302148,40890474515,483330,483390,159588353,344069,2665650852003842,159588377,124076034,124076033,159588369,124076035,2665650852003845,159588354,483329,159588393,483330,483329,87302155,87302147,31762686002,31762685966,31762685953,31762685970,40889491467,2665651103662082,10477123149859,10477123149832,10477123149825,10477123149849,2665651103662085,10477123149829,2665651103662082,10477123149826,10412663832578,10412663832578,10412663832639,10412663832581,483330,622593,10486034792450,483329,274433,339969,70459398,344065,88354822,622628,483330,622593,10486034792450,692226,622593,135168,204805,274438,274435,692225,274436,692225,274435,483329,274436,483374,483356,483355,274438,483347,483398,483357,483351,483366,692225,274438,45489598572,692460,274437,274433,692236,692275,124006402,124006418,692225,692265,124006401,692252,692255,692258,692249,692240,692235,692245,692293,483329,274437,483329,483344,483329,483339,692232,483341,692232,692240,483331,692256,692229,483338,483349,483329,692225,483351,692232,692262,483329,274438,692225,274435,274436,483329,204804,204803,159518721,274434,274436,274434,159518721,483329,274436,483359,483398,483357,483351,483366,159518721,274437,274433,483342,159518733,159518739,159518756,483329,159518736,483330,483337,159518721,159518742,483337,159518744,483343,274438,159518770,159518808,159518749,159518731,159518738,159518725,159518742,159518736,159518749,159518725,274441,274434,40872579128,40872579109,124006411,124006423,124006420,10477106237470,10477106237480,159519024,483329,274437,483329,159518733,483330,483329,483339,159518730,483340,483337,483329,483346,483337,159518727,159518740,159518735,159518737,483329,159518738,483330,483329,483355,483337,483329,159518721,159518736,159518741,159518735,483329,274438,274434,159518721,274436,483329,692225,204801,204802,274436,274434,274435,274437,274434,274435,274436,274838,274923,274433,275214,274887,274434,275160,274433,275368,274981,274435,275189,274434,275267,274433,274942,274434,274435,274436,274437,692225,204801,204802,204801,274435,123936770,274435,274436,692300,692273,692236,692275,692311,692244,692265,692238,692238,692261,692255,692258,692249,692240,692235,692245,692293,274438,177483809,692945,274438,177483832,177483828,693155,274437,274433,692234,692441,692245,692267,692270,692269,692242,692235,692253,692284,692242] = 248707765239808 := by decide +kernel
def c4 : K 248707765239808 [1081153893,540576947,135144237,67572119,16893030,270288496,1081153988,1081153989,540576995,135144249,67572125,33786063,16893032,135144264,270288530,1081154124,2162308250,2162308251,540577063,67572133,270288536] [274438,177483961,177483788,177483790,177483809,177483792,177483787,177483794,177483800,693055,274436,274434,692251,692251,692234,692316,692250,692240,692242,692235,692255,692244,692269,692274,692242,692248,692244,274446,274433,692308,692239,692242,692235,692254,692249,692234,692311,692254,692242,692245,692250,692249,692243,692244,692234,274441,692225,274435,274436,274437,483328,204801,204801,483329,274436,483363,483356,483351,692225,692316,692251,692255,692258,692249,692240,692235,483335,483344,483329,483339,692232,483341,692232,692240,483331,692256,692229,483338,483349,483329,692225,483351,692232,692262,483329,274438,483347,483357,483345,177483777,177483817,483329,483844,483344,483329,483339,483340,483343,483337,483329,483346,483337,483353,483330,483346,483342,483407,483349,483329,483355,483337,483329,483356,483330,483400,692225,274438,177483882,177483809,177483814,177483781,124006624,124006401,124006411,124006417,124006401,124006411,124006412,124006438,45489598504,45489598477,45489598473,45489598499,45489598522,693086,274437,274433,692269,692269,692242,692235,124006408,124006424,124006402,124006418,124006414,692225,692250,692240,692242,692235,124006407,692308,692239,692242,692235,692254,692249,692234,692311,692254,692242,692245,692250,692249,692243,692244,692234,483332,274437,483329,483356,692235,692247,483331,692246,483338,483350,483338,483329,483352,692231,692247,483331,692233,692244,483331,692265,692229,483338,274438,692225,274435,274436,483329,204804,88215553,88215568,483340,88215557,483342,88215557,31763599382,31763599361,483329,692239,483359,692225,88215557,483342,88215557,31763599396,692232,483329,692290,88215557,692278,88215557,692269,88215557,692240,692233,692238,483347,204803,40890404865,40890404880,483346,40890404870,40890404870,483336,40890404869,10477124063255,10477124063233,483334,483372,483349,483357,483407,40890404881,40890404925,40890404936,40890404872,40890404919,40890404951,40890404876,40890404879,40890404888,40890404882,483334,692225,204800,204801,177414716,177414161,177414152,177414181,177414175,177414178,177414162,177414149,177414166,177414177,177414193,177414162,177414177,177414182,177414167,177414160,177414155,177414176,177414149,177414168,177414204,159715438,159715488,45149917185,159715479,159715494,45149917214,123937330,123936779,123936769,123936779,123936796,123936812,123936779,123936769,123936779,123936780,123936961,123936790,123936769,123936781,123936769,123936799,45489528973,45489528861,45489528910,45489528846,45489528841,45489528867,45489529156,45489528857,45489528850,45489528841,45489528882,159715527,159715617,11576600236033,159715601,159715785,11576600236033,159716486,159715777,159715639,159715333,159715350,695896,204800] = 248716321619968 := by decide +kernel
def c5 : K 248716321619968 [540577074,540577075,135144269,67572135,8446517,4223259,1055815,131977,527912,4223304,16893220,67572884,67572885,33786443] [204802,204801,159715347,176492545,692362,692239,692242,159715364,692225,692229,692269,692290,159715330,692225,692265,692316,692250,692240,692242,692235,692253,692269,692242,123936770,123936792,159715330,176492545,123936842,123936788,123936770,123936786,123936782,692225,692255,123936769,692251,692261,159715330,692225,692265,692316,692250,692240,692242,692235,123936775,123936799,123936770,692225,692264,692242,123936769,159715363,176492545,692605,692260,159715330,692225,692265,692316,692250,692240,692242,692235,692269,159715330,692225,692240,692317,692239,692242,692235,692254,692254,692240,692235,159715336,692225,692303,692239,692242,692235,692304,692247,692244,692251,692234,692311,692249,692242,692240,692250,692244,692243,692244,692234,692816,692303,692234,692266,692269,692242,692265,692264,692242,692243,692244,692383,692244,692269,692242,692245,692258,692250,692297,692249,692242,692240,692250,692244,692243,692244,692234,692250,692473,692263,692264,692242,692243,692244,692305,692249,692242,692240,692250,692244,692243,692244,692234,692306,692241,692244,692252,692243,692244,692234,692244,692250,692260,692243,483329,204804,204802,483329,483350,483329,483339,159715342,483330,483329,483339,159715338,483340,483337,483329,483346,483337,483495,483351,692235,483346,692232,692240,483331,159715336,692225,692303,692239,692242,692235,483335,692248,483331,692268,692229,159715356,159715343,159715345,692225,692248,692247,692268,692247,692234,692246,483338,483350,483338,483329,483352,692231,692242,483331,692233,692244,483331,692260,692229,483338,483356,483329,483341,483329,483359,483345,483329,483337,483348,483337,483329,483372,483346,483329,483350,483337,483329,483351,483330,483395,483580,483356,483338,483329,692230,483352,483329,483350,483337,483329,483351,483330,483395,692225,483356,483330,692225,692264,692242,483329,692296,692249,692242,692240,692250,692244,692243,692244,692234,483332,692260,483331,692233,692482,692295,692249,692242,692240,692250,692244,692243,692244,692234,692271,692239,692250,692272,692229,692316,692242,692243,692244,692234,692260,692229,692252,692240,692260,692253,483329,204806,204801,483373,177414161,483358,483392,483460,692225,204803,204801,204803,692243,483357,692253,692263,692265,692243,483329,204804,204801,204802,692255,692244,692274,692253,123936801,123936778,123936769,692230,692257,123936771,692233,692248,692253,123936769,483329,274433,70459399,483366,483342,483329,483357,483342,483329,483429,483357,274438,177414145,177414161,177414152,483337,483347,177414152,177414162,177414152,177414178,177414172,177414177,483329,177414159,483348,274438,159715341,45149917185,483347,483352,483330,159715342,483529,483374,274438,124006652,124006401,159715338,124006402,124006401,124006422,124006409,124006401,124006532,124006415,124006410,124006401,124006424,483442,274438,692242,70459395,204804,274438,692239,483329,159715359,692225,692240,692264,692264,692242,483329,692240,483347,274438,159715351,692225,692240,692305,692249,692242,692240,692250,124006425,692232,159715330,692225,692291,692249,692242,124006401,692243,124006403,692233,692244,124006403,692252,692253,692260,692243,483329,274438,70459417,204803,274438,692255,692229,692267,692239,692250,692277,159715338,159715349,159715343,692225,692263,692239,692250,692302,692242,692243,692244,692234,692260,692229,692260,692239,692264,692253,274438,123936769,123936796,123936778,123936769,692230,692252,123936771,692233,692243,692253,123936769,274438,692250,483329,70459398,204801,274438,622593,688129,135168,135168,204803,204802,274436,274434,622593,274437,274434,622593,274436,22601207811,274438,622615,622680,622606,622601,622614,622618,274442,274434,159658019,623186,274438,622755,622633,622600,622613,622630,622608,622612,622597,622608,274435,274435,159658239,159657989,159658006,159658062,159658004,159657999,159658001,159657996,159658008,159657998,623097,274437,274433,622605,622620,622604,622610,622640,622628,622604,622599,274438,274434,622593,274436,274437,204803,204802,204802,177344513,274435,274437,177344513,274435,274436,22601207811,274438,45435981853,177345134,274437,274433,177344521,177344730,177344557,177344557,177344530,177344523,177344539,177344550,177344535,177344561,177344538,274438,45435982025,45435981847,45435981840,45435981835,45435981856,45435981829,45435981847,45435981838,177345384,274436,274434,177344593,177344538,177344528,177344530,177344523,177344543,177344532,177344599,177344527,177344530,177344523,177344542,177344537,177344522,177344599,177344542,177344530,177344533,177344538,177344537,177344531,177344532,177344522,274440,274433,177344541,177344535,177344522,177344567,177344532,177344538,177344570,177344517,274447,177344513,274435,274436,274437,622593] = 249120988069888 := by decide +kernel
def c6 : K 249120988069888 [67572888,270291556,1081166228,1081166229,540583115,135145779,33786445,16893223,8446612,67572904,67572905,33786453,270291632,540583266] [204803,204801,123867137,274436,22601207811,274438,622679,622755,622633,622600,622613,622630,622608,622612,622597,622608,274436,274434,159658134,159658033,159658020,159657999,159658001,31745773571,31745773582,31745773569,31745773579,31745773582,31745773580,31745773587,31745773577,31745773569,31745773586,31745773577,31745773626,10477106237456,10477106237441,10477106237451,10477106237453,10477106237447,10477106237518,10477106237519,623097,123867137,274437,274433,622611,123867161,622603,622603,123867137,622607,123867138,622593,622608,123867154,123867146,123867137,123867160,622599,622610,622604,622599,123867137,274438,274434,622593,274436,123867137,204801,204801,45489459201,274436,22601207809,274438,11645337342570,11645337341965,11645337341961,11645337341987,11645337342010,275297,274434,11645337342251,11645337341965,11645337341961,11645337341987,11645337342010,11645337341953,275252,274433,11645337342137,11645337342033,11645337341986,11645337342026,45489459906,274437,274433,45489459248,45489459231,45489459210,45489459233,45489459284,45489459230,45489459210,45489459207,45489459228,45489459210,45489459273,274438,45489459201,274435,274436,45489459201,622593,204805,204801,204801,274436,22601207811,274438,622606,622601,622656,622634,622600,622613,622826,622605,622620,622604,622610,622640,622628,622604,622599,274436,274434,159658070,159658000,623709,274438,622634,622606,622821,622611,622637,622603,622617,622597,622608,622672,622610,622604,622599,622622,274440,274435,159658199,159658008,159657998,159658052,159658002,159658002,159658010,623192,274437,274433,622608,622610,622621,622604,622599,622660,622606,622624,274442,274434,622593,274436,274437,88215553,204804,88215553,88215568,622637,88215557,622608,88215563,622601,622597,622608,88215627,88215631,88215653,88215600,622696,622612,622608,88215563,622659,88215557,88215570,622606,622604,622599,622650,622603,622607,622597,622608,88215557,40890404915,40890404885,40890404879,622708,88215557,622618,622604,622599,88215557,622617,622615,622607,622604,204802,45453807617,45453808238,45453807763,45453807710,45453807698,45453807680,45453807636,45453807635,45453807636,45453807626,45453807642,45453807721,45453807674,45453807693,45453807636,45453807650,45453807621,45453807714,45453807832,45453807617,45453807788,45453807641,45453807634,45453807788,45453807700,45453807635,45453807632,45453807652,45453807645,622593,204802,31763599361,31763599376,31763599372,31763599361,10477124063246,10477124063233,622659,31763599365,622603,622607,31763599362,622593,622608,31763599366,622600,31763599362,622593,622608,31763599361,622610,31763599362,622593,31763599481,31763599369,31763599495,31763599383,31763599362,31763599504,31763599414,31763599370,31763599361,31763599384,31763599372,31763599375,31763599370,31763599361,31763599384,31763599367,31763599388,31763599370,31763599361,622598,622630,622603,622607,622597,622608,622842,622608,622635,622618,622604,622599,622606,622597,622608,622667,622605,622604,622599,622617,622615,622607,622604,31763599361,204802,11645355167745,11645355168832,11645355167794,11645355167753,11645355167944,11645355167753,11645355167751,11645355167908,11645355167886,11645355167825,11645355167754,11645355167751,11645355167772,11645355167754,11645355167753,11645355167770,11645355167754,11645355167751,11645355167772,11645355167754,11645355167748,11645355167787,11645355167754,11645355167751,11645355169254,622593,204800,204801,204801,331787,622600,622620,622607,622637,622603,331779,177541144,176492567,124063768,45489655819,45221220386,45221220362,45221220354,622622,331781,622604,622610,331782,622603,177541127,622602,124063748,45489655809,622593,622620,622604,622599,622655,622601,622619] = 249131926814720 := by decide +kernel
def c7 : K 249131926814720 [540583267,135145817,67572909,33786455,4223307,2111654,67572960,67572961,33786481,16893241,8446621,4223311,263957,131979,32995,8249,4125,2063,129,65,528,1058,16944,271120,542242,2168972] [622632,622603,622607,622597,622608,622842,622608,622635,622618,622604,622599,622606,622597,622608,622667,622605,622604,622599,622617,622615,622607,622604,624100,622614,622635,622618,622604,622599,622799,622622,622602,622619,622604,622599,622655,622601,622619,622621,622597,622620,622597,622608,622667,622605,622604,622599,622617,622980,622610,622604,622599,622655,622601,622619,622626,622654,622610,622636,622601,622612,204806,204801,622614,622621,622597,622728,622633,622626,622607,622604,622615,622597,622650,622608,622607,622604,622609,622621,204802,204801,204804,159588492,159588376,159588378,159588392,159588361,623099,204804,204801,204802,622633,622625,622597,622623,622607,622604,622664,622615,622597,622624,622601,622612,204805,204801,204801,622615,622621,622669,622615,622601,622612,622619,274442,70459394,331791,622673,331781,622601,622620,622603,331788,622619,622630,622600,622597,622608,622608,622611,622597,274444,331779,45418352648,124063774,124063745,11645319712769,331859,159658006,159657996,124063746,159657985,11645319712790,11645319712777,159657991,159657995,159658005,159657999,331781,331982,45418352696,124063813,11645319712769,622847,274438,331781,622599,622604,622635,331794,622603,622635,622601,31745970178,622593,622608,622667,622605,622604,622599,622624,622616,622607,622604,274438,331782,622600,622597,622608,622667,124063748,622629,622616,622615,622597,622645,622603,622607,622604,622604,622621,274438,622610,70459400,204805,274438,331779,124063767,331819,177541137,176492546,124063764,124063753,124063745,45489655809,45221220354,331842,177541132,45489655866,331877,177541164,176492588,176492545,124063748,45489655809,45221220354,274606,159588353,331781,177541136,159588353,159588364,159588373,159588367,45489655809,159588353,159588373,159588363,331791,159588363,159588373,159588367,177541121,159588353,124063748,45489655809,159588353,159588376,159588361,159588369,159588370,159588370,159588371,159588373,159588387,159588361,274441,331781,177541125,45489655851,331849,177541159,176492565,176492564,31745970192,31745970186,31745970177,31745970200,45489655815,11576618061860,11576618061834,11576618061825,11576618061855,11576618061834,11576618061826,274651,331782,177541197,176492580,176492545,176492575,176492546,124063748,45489655809,45221220354,274801,622623,70459396,204803,274438,331781,622618,331782,622617,622606,622604,622599,622655,622601,622632,622615,622597,274446,331782,622605,622604,622599,177541151,177541125,622602,31728144388,11645319712769,622593,622610,622614,622607,622604,622659,622610,622597,622619,622601,622612,274438,622617,70459397,204802,274438,331782,622616,177541141,177541136,622603,124063748,45489655809,622593,622624,622621,622664,622610,622601,622612,622614,274448,622628,622601,70459404,204801,274438,692225,622593,483329,135174,135169,483329,204805,204801,483329,274436,22601207810,483329,274437,483329,692238,622593,622617,692229,622593,692238,622593,483329,274438,692225,622593,274436,483329,88215554,483329,204804,88215553,622613,483330,622593,622608,483341,483338,483329,483352,622599,622605,622604,622599,483329,88215557,483340,483342,483329,483346,40890404894,483330,483329,40890404881,483331,40890404874,483393,622593,88215557,622601,622619,483333,622617,483330,622593,622612,692225,622593,622616,622604,622599,45453807647,45453807621,622602,622601,622619,692229,622593,88215557,692234,622593,88215557,622624,688129,692229,622593,483329,204806,204801,622616,483330,622593,483358,483338,483329,622598,622608,622607,622604,483329,483358,483338,483329,177414150,177414177,483331,177414153,177414168,177414173,483329,622593,622614,622607,622604,622664,622615,622597,622624,622601,622612,483329,692225,622593,204804,204801,204802,622621,622597,692233,622593,622632,688129,692229,622593,622622,123936770,622593,622612,692225,622593,622612,688129,692229,622593,123936769,483329,274433,70459399,331789,483329,622600,483330,622593,622608,331778,483329,483343,483338,483329,483352,622599,331780,124063745,622605,622604,622599,483329,622610,483330,622593,483353,483338,483329,622598,622603,622607,622604,483329,274438,177414145,331779,483329,177414163,159657985,177414145,159657998,177414145,159657985,331780,124063745,177414177,177414149,483338,483356,483338,483329,177414150,177414172,483331,177414153,177414163,177414173,483329,622593,274438,331780,124063745,622601,331789,124006401,622610,622614,622607,622604,622659,622610,622597,622619,622601,622612,483329,274438,622628,483330,622593,692231,622593,70459396,204803,274438,331780,124063745,331781,124063745,692233,622593,622617,622597,692233,622593,622622,688129,692229,622593,274438,123936769,622617,123936770,622593,622612,692225,622593,622607,688129,692229,622593,123936769,274438,622614,688129,622603,688129,483329,70459398,204801,274438,344065,135175,344065,204806,344065,622632,622614,483335,204802,344065,204804,177344513,177344566,483329,622593,204804,344065,204802,622621,622633,123936770,622593,483335,22618968066,204807,70389766,70389762,622593,70389764,483329,88285201,483347,622593,88285189,622611,31763668994,622593,483335,70389780,45451776011,483348,40872579091,40872579083,483334,483434,622610,70389766,622622,622616,622607,622604,622609,31745773570,622593,31745773593,31745773578,31745773569,622598,622603,622607,622604,31745773569,622610,483335,70389766,204803,204804,45435981826,45435981827,45435981828,483329,88285189,87298059,45435981825,483348,45435981825,88285189,45184454658,483344,88285189,31763669029,31763669006,31763668993,483329,45435981846,40890474502,45435981825,40890474497,483343,40890474501,40890474517,10477124132909,10477124132872,10477124132865,483332,45435981851,45435981849,45435981839,45435981864,45435981853,11645337342007,11645337341987,11645337341962,11645337341959,11645337342021,483359,45435981830,622593,204805,204802,88346628,88346629,88285187,87298059,622616,622607,622604,45452890115,622676,88285189,622615,622597,88285197,622611,622601,622612,622617,87298059,622604,622621,45452890114,45452890135,45452890126,45452890128,622593,31763668997,622610,622597,622619,31763668994,622593,622612,31763668998,622610,31763668994,622593,622612,31763668993,622628,31763668994,622593,622622,45452890140,622593,622615,622627,622601,483335,344065,204806,344065,692253,622593,135173,344065,135170,204804,344065,204802,622644,688129,622603,688129,204805,344065,204801,123867137,22618968066,70389762,204805,204802,70389764,70389765,88285187,70389766,88285189,88285204,622608,688129,692229,622593,70389787,31761567750,622607,688129,692229,622593,31761567748,622614,688129,622603,688129,70389766,204806,204801,31745773573,88285186,31745773575,87298052,31745773569,31745773569,622614,688129,692235,622593,31745773574,344065,204806,344065,622620,688129,483329,274433,339969,135174,274433,339969,22349549575,274438,344065,204801,270337,335873,552961,618497,684033,483329,548865,614401,65536,135169,204807,552974,483339,548865,274438,483363,483347,483329,692225,552961,274437,552961,36362792982,124006423,692232,552961,483329,548865,204804,483375,483347,483329,274438,483365,483347,483329,274442,274433,483372,483352,483337,483329,274438,274541,274434,124006432,124006414,274528,274433,124006421,124006428,124006402,483400,274437,483329,483348,483338,483329,483352,692231,552961,204804,692256,552961,552994,692232,692257,552961,274438,692476,552961,274437,552961,553002,552967,552977,692231,692254,692242,552961,274438,552980,552969,177483797,552961,177483790,553037,692225,274436,274434,692246,692244,692257,692243,141832193,692234,552964,483329,548865] = 1233875384664064 := by decide +kernel
def c8 : K 1233875384664064 [2168973,1084487,542244,2168980,34703696,34703697,69407396,69407397,34703699,8675925,4337963,1084491,271123,135562] [204807,22600089617,483340,552961,483329,483367,483353,483372,692239,552961,552984,552969,692232,692236,692278,552961,552974,692232,692252,552961,692240,552961,692238,483347,548865,552992,483329,692225,692242,483358,552961,483329,204803,204804,10467960553485,483346,10467960553478,10467960553478,483336,10467960553477,2682143777095703,2682143777095681,483334,483372,177414145,177414156,483342,177414157,177414198,483329,141762602,141762569,141762617,141762575,141762590,141762575,141762569,45507354689,45507354702,45507354648,45507354661,45507354643,483950,483354,483329,483341,483329,483359,483345,483329,483337,483348,483337,483329,483372,483346,483329,483350,483337,483329,483351,483330,483395,483580,483356,483338,483329,483378,483383,483392,483460,692225,552961,204803,204803,552961,553006,552979,552967,552977,692231,692244,764074223522152450,764074223522152451,692251,692242,552961,2685511031455749,692244,692243,552961,764074223522152449,692247,36362723336,123936792,123936769,123936790,123936777,123936769,123936791,123936770,123936835,692225,123936796,123936770,692225,692264,692242,123936769,692296,692249,692242,692240,692250,692244,692243,692244,692234,123936772,692260,123936771,692233,552961,553016,552977,552969,552977,692225,692252,692263,692265,692243,552961,552983,552969,552977,692225,692257,692243,552961,692252,552961,692240,483329,548865,204806,204801,692225,204803,204801,552961,483329,274433,70459399,552989,483329,483354,552961,483329,274452,177414145,177414156,483348,552961,483329,274454,483371,141832230,141832204,141832201,141832209,483329,552978,483329,274438,692225,70459395,204804,274438,692237,483347,692247,692253,692260,692243,483329,274459,141762561,141762577,124006403,141762564,124006405,124006401,141762562,692225,692252,124006403,692233,141762561,124006401,692250,483329,274438,552961,483329,70459398,204801,135169,135171,159449089,204803,177344544,177344525,483342,483352,177344520,159449089,177344513,274438,159449120,159449105,124006402,124006401,11645337341979,11645337341961,159449095,159449104,159449109,159449103,177344513,159449089,483329,274437,483329,177344536,159449089,177344513,159449102,177344513,159449089,204805,141692953,141692954,141692963,159449089,274437,274433,36309176334,159449108,159449105,159449093,159449134,159449104,159449109,159449103,141692929,159449089,274438,141692949,141692937,159449092,141692929,274435,274435,141692949,141692943,40872509455,40872509455,40872509464,141692929,159449089,141692929,204803,45507285033,45507285036,45507285034,274438,274688,274433,11649900744735,45507285176,274437,274433,45507285083,45507285055,274438,11649900744766,45507285168,274436,274434,11649900744836,45507285011,159449089,483329,204805,483356,483329,40872509455,483330,483329,483355,483337,483329,483475,483348,483338,483329,483352,159449095,274437,274433,159449111,483330,159449104,159449109,159449103,159449153,483329,159449117,483330,483329,159449105,483331,159449098,274438,159449104,159449136,159449102,124006402,124006401,159449104,159449168,159449106,159449100,159449095,274436,274434,40872509503,40872509451,124006412,124006417,124006414,124006401,124006418,10477106167853,10477106167816,10477106167809,10477106167833,10477106167821,10477106167815,159449158,483329,274437,483329,159449111,204807,22600089604,22600089613,483346,40854683649,22600089605,40854683667,8131498344450,40854683649,483334,483372,483349,11636191657989,483342,11636191657989,2981210939850788,2981210939850761,483335,9299729448990,9299729449000,9299729449003,9299729448967,9299729448991,9299729448975,9299729448969,2982379170955368,2982379170955332,2982379170955280,2982379170955313,2982379170955283,483950,483354,483329,483341,483329,483359,483345,483329,483337,483348,483337,483329,483372,483346,483329,483350,483337,483329,483351,483330,483395,483580,483356,483338,483329,483378,483383,483392,483460,159449089,204802,204804,204801,11567472181249,159449108,159449107,159449093,159449170,159449115,159449115,159449109,159449103,159449105,159449093,159449129,159449099,159449109,159449103,159449100,159449103,159449112,159449106,159449636,483329,159449110,483330,483329,483350,483337,483329,159449089,159449099,159449109,159449103,483329,483350,483337,483329,483337,483355,483330,483390,159449089,159449104,159449109,159449103,159449148,159449109,159449099,159449122,159449097,159449105,159449106,483329,159449129,483330,483329,159449124,159449104,483334,483388,159449089,159449110,159449112,159449114,159449128,159449097,483332,204802,204803,2683312008200194,763791649033814017,159449089,2665651102679055,123936780,123936769,123936781,123936769,2665651102679066,123936772,159449089,2665651102679047,2665651102679059,159449092,2665651102679042,2665651102679043,123936769,159449106,123936770,123936769,2665651102679042,159450175,159449126,159449099,159449103,159449093,159449104,159449338,159449104,159449131,159449114,159449100,159449095,159449102,159449093,159449104,159449163,159449101,159449100,159449095,159449113,159449111,159449103,159449100,159449110,159449117,159449093,159449224,159449129,159449122,159449103,159449100,159449111,159449093,159449146,159449104,159449103,159449100,159449105,159449117,204802,204803,204802,2964786984910849,40854683680,40854683675,40854683669,40854683663,11498752704551,40854683711,11498752704533,40854683649,11498752704515,40854683670,40854683659,11498752704526,40854683673,40854683657,40854683665,11498752704513,40854683649,40854683676,123936771,764055463105003521,10477088342041,10477088342017,10477088342057,10477088342083,10477088342232,10477088342371,10477088342067,10477088342024,10477088342017,2947126079390083,2947126079389839,2947126079389756,2947126079389750,2947126079389716,2947126079389710,2947126079389704,2947126079389749,2947126079389752,2947126079389700,2947126079389703,2947126079389748,2947126079389716,2947126079389710,2947126079389704,2947126079389706,2947126079389698,2947126079389752,2947126079389710,159450013,483329,204804,204802,483329,759270388500922371,159449112,483330,483329,483358,483338,483329,159449094,159449104,159449103,159449100,483329,483358,483338,483329,483355,483342,483329,483368,483338,483329,483405,159449089,159449110,159449103,159449100,159449160,159449111,159449093,159449120,159449097,159449108,483329,204806,204801,204802,204801,159449089,204804,204801,483329,274433,70459399,483365,159449089,159449102,159449107,159449093,483335,274452,483362,40872509459,40872509451,483334,483434,159449106,274438,159449118,159449112,159449103,159449100,159449105,124006402,124006401,124006425,124006410,124006401,159449094,159449099,159449103,159449100,124006401,159449106,483335,274438,70459394,204805,274438,483349,483368,483424,274454,40854683649,40854683664,40854683667,40854683669,40854683683,40854683657,483332,274459,124006574,124006410,124006401,124006422,124006414,124006401,124006435,124006410,124006401,124006472,483359,274438,159449089,70459396,204803,274438,159449118,159449111,159449093,159449113,159449103,159449100,159449155,159449106,159449093,159449115,159449097,159449108,159449113,274438,123936769,159449124,123936770,123936769,274444,483329,70459398,204801,692225,552960] = 1234476680085504 := by decide +kernel
def c9 : K 1234476680085504 [1084504,1084505,542253,271127,33891,271136,542274,1084550,34705632,138822532,1110580264,1110580265,555290133,277645067,69411267,34705634,555290160,555290161,277645081,138822541,69411271,8676409,4338205,2169103,542276,1084554] [135170,135170,552961,11658847125505,36362653698,11658847125506,552961,204807,22600089603,552961,553006,552979,552967,552977,692231,2984664899846146,552961,22600089605,692244,692243,552961,2984664899846145,692247,2383076614340616,8131498344472,8131498344449,2981210939850774,2981210939850761,692403,8131498344453,692264,692242,692243,692244,8131498344462,692240,692250,692244,8131498344451,692233,692244,8131498344451,8131498344457,692243,8131498344451,692233,692244,8131498344451,8131498344452,692260,8131498344451,692233,552961,553016,552977,552969,552977,692225,692252,692263,692265,692243,552961,552983,552969,552977,692225,692257,692243,552961,692252,552961,692240,204803,10467960553475,45255557122,195530943627919491104,45507354707,45255557122,45507354625,10467960553477,10467960553497,10467960553481,45507354628,45255557121,10467960553500,45255557121,687211694951366659,2682143777095704,2682143777095681,2682143777095897,2682143777095861,2682143777095710,2682143777095808,2682143777095769,2682143777095688,2682143777095681,2682143777095705,2682143777095693,2682143777095687,2682143777095686,2682143777095714,2682143777095688,2682143777095681,2682143777095705,2682143777095693,2682143777095687,2682143777095681,2682143777095731,2682143777095688,2682143777095681,687211694951366660,45255557122,45255557422,45255557122,45255557254,45255557122,45255557157,45255557141,692225,552961,11658847125505,204805,204802,686930219974656002,2664551591051265,552961,552981,552970,552977,552969,552977,553014,552991,552993,552969,552977,552973,552975,553042,552996,552977,553292,552997,553006,552977,553041,552996,692225,11658847125506,552961,204806,204801,692225,11658847125506,552961,204805,204801,274433,70459399,552989,552969,552970,552999,552972,552969,552977,553065,552974,552970,552972,552969,552977,553009,552986,552994,274441,177414145,177414166,177414173,177414180,177414163,552961,552977,552969,552977,177414145,177414172,177414163,552961,177414167,552961,177414160,177414170,274438,11585458339842,11585458339842,11585458339963,11585458339842,11585458339872,11585458339861,552991,274438,552991,553001,552977,553036,552991,552983,552989,274439,692225,11658847125506,552961,70459397,204802,274438,552996,692225,11658847125506,552961,692270,552961,11658847125505,274438,70459398,204801,483329,548865,135169,88145921,204806,204801,553019,483329,692225,204803,204801,204803,692278,483329,552961,483329,552977,88145924,552961,9308892889095,552970,483329,548865,88145930,483340,552961,483329,70389766,88145926,88145921,483337,88145936,11649900744705,31763529736,11649900744714,88145924,88145921,31763529736,31763529741,483351,88145924,483329,483339,483329,483339,88145937,483340,88145925,483342,88145925,31763529750,31763529729,483329,692225,552961,70389765,552961,88145924,552961,610067622399115279,692255,552961,9308875132930,88145923,31745773569,31745773582,692232,36326932481,31745773571,552967,552981,552969,692232,88145925,692278,552961,88145925,692240,552961,692238,483329,548865,70389766,552986,483329,692225,70389763,70389763,483358,552961,483329,88145921,70389766,204818,88145934,88145921,483343,483342,88145926,88145922,31763529741,88145968,88145921,31763529734,483357,88145924,483329,483339,483329,483339,483340,88145933,483346,88145925,483340,88145925,31763529750,31763529729,483334,483350,88145935,10467708895233,483343,483342,177414145,88145925,177414206,88145924,88145921,31763529734,177414185,483329,88145924,483329,483342,177414152,177414160,483331,483362,177414145,88145925,483342,88145925,31763529764,177414152,483329,88145935,88145921,9299730432006,141762619,88145924,141762561,11585491042306,141762570,141762593,88145926,88145923,141762567,141762598,88145923,88145922,9299730432050,9299730432007,141762567,88145930,141762571,141762569,88145932,141762598,88145925,141762575,141762569,45507354641,45507354643,10467708895236,10467708895234,2682143525437453,88145968,88145921,45507354677,88145924,45507354625,45507354661,45507354663,88145925,2982379171938315,45507354698,88145923,88145922,2982379171938381,45507354646,45507354670,88145925,45507354687,88145925,45507354643,10467708895334,10467708895234,10467708895238,2682143525437443,2682143525437454,88145945,88145921,45182353409,88146014,764074218690510858,88145988,88145922,88146060,88145921,764074223002124290,88146039,88146035,88145923,88146071,88145922,11585222606850,88146000,88145921,2948216497897518,2948216497897493,88145986,88145991,88145979,88146007,483402,483385,483339,483329,483339,10467708895242,483329,10467708895240,483330,483329,483339,10467708895242,88145924,88145921,483337,483406,483342,483337,483329,483346,483337,88145931,12819038513862662780289152,88145923,88145922,31763529783,31763529735,31763529740,45055624444346186793047,88145924,88145921,2965904246964226,31763529730,31763529747,31763529730,31763529746,31763529742,2948220759375918,2948220759375893,483338,88145924,483329,759270387980894211,483350,483329,483341,483329,483359,88145925,483337,483348,483337,483329,483372,88145925,483351,483330,483395,88145925,31763529782,31763529738,31763529729,31763529752,483335,483365,483422,483348,483329,483341,483329,483359,483367,483352,10467708895238,483346,483349,483484,483347,483329,483337,483348,483337,483329,483372,483381,483359,10467708895238,10467708895238,483336,483356,483527,483347,483329,483350,483337,483329,483351,483330,483395,483389,10467708895285,2682143525437463,2682143525437441,484546,88145921,483363,88145925,483352,88145925,483353,88145925,31763529769,31763529738,31763529729,483334,692242,552960,204802,552961,692247,552961,552982,692237,692255,552961,88145925,10485979414530,50074368313998240251928,692339,552961,88145924,552961,764074223270494209,552977,692239,175998814391714840578,552961,88145925,552982,40350515204,552962,40350515204,45453738006,552961,45453737995,553042,692225,88145923,88145922,764075340784205826,692240,692242,36326932481,552967,553003,552979,552967,552977,692231,88145925,692269,692242,552961,88145925,692244,692243,552961,692234,36362723333,123936801,692225,692247,175997652207941058562,123936769,123936782,692232,692240,123936771,88145931,10485979414530,175997652207941058628,123936769,123936788,123936770,123936786,123936782,692225,88145925,40618950659,45453738016,175997652207941058562,8131499327500,8131499327489,8131499327499,8131499327500,2981210940833807,2981210940833801,2981210940833827,2965812945420328,2965812945420295,2965812945420291,2965812945420294,2965812945420292,692308,2685510779797507,8131499327490,764074223270494210,764074223270494211,123936769,88145924,123936769,2984595944636419,123936789,123936769,123936790,45453737992,123936791,123936770,123936835,692225,88145925,692264,692242,123936769,88145925,692240,692250,692244,8131499327491,692233,692244,8131499327491,123936772,552961,552987,552969,553093,553000,552979,552967,552977,552981,552990,552975,552969,552974,552972,553003,552979,552975,553195,553010,552977,552969,552977,692225,692242,692278,692297,692347,692244,764074223270494210,764074223270494211,692251,692242,692461,692263,692264,692242,692243,692244,692305,692249,692242,692240,692250,692244,692243,692244,692234,692252,692263,692265,692243,552961,552980,692232,692252,552961,692240,552961,692238,692459,552961,2685510779797507,692244,692243,552961,764074223270494209,552980,552969,552979,552975,553032,552987,692225,692301,692241,692244,692252,692243,692244,692234,692244,692250,552961,552978,552969,552977,692225,692257,692243,552961,692252,552961,692240,88145921,553006,552972,552969,552977,692225,88145925,692253,692260,692243,552961,88145925,692247,552961,692240,692250,483329,548865,204807,552984,483340,548865,177414171,552961,483344,548865,483416,483354,483338,483329,552966,483329,22601072657,552971,483329,22601072645,483342,552961,483329,552997,483329,552975,483329,11636192641029,483348,552961,483329,483376,483362,483371,483434,552978,483329,553007,483329,692225,204804,204803,692256,692247,483347,692258,483331,692233,692268,141762561,692244,141762583,141762569,141762577,692225,692257,692243,141762561,483329,22601072644,483377,692225,22601072645,483347,22601072645,692240,692260,8131499327491,692233,483329,692357,9299730432005,692253,692260,692243,9299730432006,692239,9299730432007,692244,692253,9299730432005,692247,9299730432001,692240,692250,483329,692248,692266,483329,552961,483329,88145921,204806,204801,135193,40890335233,204806,204801,40890335272,40890335254,483335,204802,204801,204804,483405,40890335233,204804,204801,204802,40890335261,40890335273,123936770,123936769,483335] = 1236229026742272 := by decide +kernel
def c10 : K 1236229026742272 [17352880,138823048,555292196,555292197,277646099,1110584400,1110584401,555292201,1110584404,1110584405,555292203,138823051,34705763,17352882] [70389761,40890335233,204806,204801,45435981829,45435981839,483329,45435981835,40890335237,10481684447234,40890335317,40890335234,10477123993607,40890335259,40890335234,10477123993606,483349,40890335236,483329,2965899951996931,483360,40890335237,483339,40890335238,483337,40890335237,483375,45435981830,36308193282,40890335235,36308193281,36308193302,45435981837,45435981855,36308193281,40890335236,40890335234,40890335245,40890335351,2665650582650883,11576634638368,2665650582650912,2665650582650890,40890335240,11645337341953,11645337341966,11645337341961,11645337341987,40890335241,40890335235,40890335240,40890335241,40890335247,40890335233,40890335312,40890335233,763773987608264707,40890335289,40890335304,40890335240,40890335287,40890335319,40890335244,40890335247,40890335256,45435981828,763788144055222277,11649899761665,763788144055222274,36291481609,45435981837,195530363094621552642,11649899761665,45435981825,763788144055222276,45184319503,763788144055222274,195530363094621552697,763788144055222317,763788144055222275,758984308816019457,763788144055222274,11645337341953,11645337341966,11645337341961,11645337341987,11645337341959,763788144055222276,763788144055222275,45184319489,763788144055222274,195602420684364578817,763788144055222350,763788144055222275,2947125559361537,763788144055222274,195530363094621552644,11576634638374,195530363094621552642,2947125559361539,40890335751,483329,45435981829,483329,194373219387819884547,40890335250,483330,483329,483350,483337,483329,483351,483330,483395,40890335237,483337,40890335257,483330,483390,40890335238,40890335250,483330,40890335233,483387,40890335237,40890335253,40890335243,10477123993644,10477123993608,10477123993601,10477123993625,10477123993613,10477123993607,483329,45435981830,483389,45435981826,45435981841,483361,45435981827,45435981827,483357,45435981828,45435981826,45435981845,11645337342000,11645337341962,11645337341959,483329,40890335233,45435981830,204823,36309176327,40890335239,40890335233,45182353409,687209358203879426,687209358203879430,36309176386,40890335236,40890335234,40890335235,40890335284,40890335235,2964796145401857,40890335239,40890335237,40890335254,40890335269,40890335235,40890335238,40890335237,40890335254,40890335233,40890335271,40890335233,195526140901016600578,40890335242,40890335282,40890335238,40890335270,40890335260,40890335241,40890335237,40890335248,36309176325,36309176321,687209358203879429,687209358203879425,45418287105,36309176321,687209358203879425,36309176329,11649899761677,45418287135,36309176321,36309176321,686927878932267013,687209358203879425,11498232676353,686927878932267009,687209358203879425,687209358203879547,687209358203879425,687209358203879425,687209358203879426,758984308816019457,687209358203879425,140775426,140775448,140775427,140775430,140775428,687209358203879429,687209358203879425,687209358203879425,687209358203879426,11649614614529,687209358203879425,11649614614530,11649614614563,11649614614537,11649614614537,11649614614535,687209358203879430,687209358203879425,687209358203879425,687209358203879426,758984308816019457,687209358203879425,2385271057612833,2385271057612810,764074232682643541,687209358203879509,687209358203879425,687209358203879425,687209358203879426,40620916737,687209358203879425,195526140901016600579,2947125559361537,195526140901016600655,40890335822,36309176326,123936769,40890335236,123936769,195526140901016600578,40890335242,123936780,123936769,40890335242,123936770,123936769,123936799,40890335238,40890335241,123936770,123936769,40890335238,123936794,40890335237,40890335243,2682143778078739,2682143778078721,123936792,36309176323,2982388315656194,687209358203879427,687209358203879427,2946026047733761,2946026047733762,40620916750,2667841016102941,40620916741,40620916738,687209358203879428,686927878932267010,687209358203879434,687209358203879426,687209358203879445,686927878932267009,686927878932267009,40890336259,36309176325,36309176322,40890335235,40890335235,40890335241,36309176322,36309176337,40890335233,36309176321,40890335233,36309176321,36309176321,40890335351,40890335283,40890335253,40890335247,40890335353,40890335241,40890335253,40890335247,40890335233,40890335356,40890335297,40890335257,36309176331,36309176390,36309176324,36309176436,36309176323,36309176351,36309176385,36309176323,36309176336,36309176327,36309176382,36309176321,36309176351,40890335246,36309176326,40890335250,36309176322,204804,204802,11649900744709,10467994042379,11649900744709,11649900744741,11649900744743,11649900744705,11649900744705,10467994042379,11498501046273,11498501046275,11498501046273,11498501046274,755027166450810978,10467994042385,158662684,140775426,194300281093574754305,140775466,140775459,140775433,140775427,140775427,140775431,763492508606009345,10467994042392,176488449,158662680,194300281093574754313,45255819266,44628770919,44628770827,764074232682643458,10421269757978,10421269757984,10467994042403,2947125827731474,2947125827731457,194301724752325246978,2965899951996932,2947125827731457,10421286469657,10421286469664,2947125827731474,11649900745259,11649900744704,11649900744705,195603001153254785026,10467961536517,2683321168691203,50055922732177007116367,2948220759375918,2948220759375893,763492508606009354,10467961536515,10467961536515,10467961536526,2685433218859023,10467961536513,2685433218859018,10467961536513,10467961536513,195531229646988443651,10467961536516,10467961536513,2947125827731459,10467961536641,10467961536611,10467961536525,10467961536590,10467961536576,10467961536537,10467961536521,10467961536529,10467961536530,123936771,11649900744707,123936769,2947125827731462,10467994042369,123936775,176488469,2947125827731457,2947125827731458,123936769,2947125827731457,123936789,123936769,123936777,123936788,123936777,123936769,123936812,123936782,123936780,123936795,123936791,123936777,123936769,123936777,123936795,123936770,123936830,123937002,11649900744708,11649900744706,50074368913223470743554,2682143778078725,2682143778078720,2682143778078721,11649900744705,2682143778078742,2682143778078721,2682143778078937,2682143778078901,2682143778078750,2682143778078848,2682143778078809,2682143778078728,2682143778078721,2682143778078745,2682143778078733,2682143778078727,2682143778078726,2682143778078754,2682143778078728,2682143778078721,2682143778078745,2682143778078733,2682143778078727,2682143778078721,11649900744709,11649900744706,11649900744741,10467994042390,45037321814365302947841,11649900744705,764056562096603138,764056562096603140,11649900744705,764056562096603138,11649900744705,11649900744705,11649900746140,11649900744833,11649900744723,11649900744797,11649900744707,11649900744831,11649900744707,11649900744735,11649900744783,11649900744705,11649900744740,10467994042405,194300281093574754313,10467994042450,11649900744709,11649900744738,11649900744741,10467994042380,194300281093574754319,10467994042553,158662673,194300281093574754305,10467994042576,158662702,158662665,194300281093574754308,10467994042785,11649900744709,11649900744738,11649900744741,11649900744705,10467994042379,176488449,194300281093574754321,10467994042538,763791644453830663,194300281093574754305,2685506451472386,10467994042546,194300281093574754364,11649900745078,10467994042382,176488449,194300281093574754320,45255819266,10467994042526,176488449,11649900744705,45255819266,11649900744772,11649900744762,10467994042412,176488449,158662684,158662660,158662673,194300281093574754305,45255819266,11649900745169,10467994042389,176488449,11649900744705,45255819266,11649900744772,11649900744762,11649900744705,10467994042418,176488491,176488449,158662659,194300281093574754305,45255819266,11649900745180,11649900744728,10467994042387,176488465,176488478,11649900744705,11649900744762,45255819265,11649900744744,11649900744758,11649900745015,40890335263,483328] = 1236235469193216 := by decide +kernel
def c11 : K 1236235469193216 [277646128,277646129,138823065,69411533,34705767,34705768,34705769,17352885,8676443,2169111,271139,135570,1084568,4338276,34706216,34706217,17353109,8676555,2169139,542285,271143,33893] [204802,483329,266247,40890335244,483330,483329,483339,40890335242,40890335233,483346,176488449,483346,176488455,176488450,687213894008111107,2947121499406385,2947121499406359,195530948172565250050,483329,49759544182046905729027,40890335237,40890335233,177475585,687213894008111107,177475585,195530948172565250050,483329,49759544182046905729027,36379561987,11649971130369,40890335236,40890335234,763776186899890177,40890335233,10477123993603,763776186899890177,10477123993601,2948225339359234,483329,759270388249264131,40890335247,483330,483329,40890335248,483341,483338,483329,483352,483354,483333,483329,483345,483342,483377,40890335237,483340,483342,483329,483346,40890335262,483330,483329,40890335249,483331,40890335242,483393,40890335238,40890335254,483330,483329,40890335249,483331,40890335242,40890335233,483396,40890335237,40890335241,483369,266249,483347,483329,483346,483354,483345,483329,483350,483337,483329,483351,483330,483395,36379561987,11649971130369,483581,759270388249264131,483349,483329,483358,483338,483329,483364,483333,483329,483390,266245,483346,483329,483350,483337,483329,483351,483330,483395,177475585,36379561987,11649971130369,2948225339359421,2948225339359281,2948225339359253,2948225339359245,2948225339359254,483333,759270388249264131,483356,483338,483329,483355,483342,483329,483368,483338,483329,483405,266246,483346,483350,483330,483380,483355,483330,177475585,177475624,177475602,483329,36379561987,11649971130369,2948225339359352,2948225339359236,483329,759270388249264131,483362,483333,483329,483372,483338,483329,483365,483330,483403,266247,177475906,177475609,177475602,177475600,177475610,177475604,177475603,177475604,177475594,36379561990,11649971130369,2948225339359329,2948225339359235,2948225339359236,140775428,45506367489,764056562364973063,2667849874276382,2667849874276389,2667849874276365,2667849874276369,764056562364973067,764056562364973059,764056562364973060,759270388249264131,483654,40890335233,40890335256,483330,483329,483353,483338,483329,483359,483333,483329,483385,40890335237,483345,483342,483329,40890335265,483330,483329,483400,40890335238,40890335264,483330,483329,40890335236,483398,40890335237,40890335250,40890335237,10477123993642,10477123993601,483358,40890335268,483330,483329,204810,266249,483365,483347,483329,266251,483399,483354,483338,483329,266251,483397,483360,483333,483329,266252,141824034,140775489,140775428,483492,10467961536529,483347,10467961536518,10467961536518,483336,10467961536517,2682143778078743,2682143778078721,483335,483373,483362,483371,483434,483377,483370,483360,483434,483978,483399,204803,204804,266245,177475598,45507416081,483348,483352,483342,483329,266246,177475597,45507416087,483347,483369,483338,483329,266250,177475606,141824003,45507416065,140775481,140775434,140775427,140775429,11649954353153,483474,10467961536517,483368,483349,483368,483424,483393,10467961536517,483355,10467961536518,10467961536519,483343,10467961536517,10467961536533,2682143778078765,2682143778078728,2682143778078721,483332,484177,483410,204804,204803,266246,483387,483363,483330,266247,36291481648,483629,10467961536517,483376,10467961536517,483355,10467961536518,10467961536519,483343,10467961536517,10467961536533,2682143778078765,2682143778078728,2682143778078721,483332,10467961536534,484152,483409,204805,204802,266247,177475626,141824009,45507416065,140775477,140775427,45506367533,45506367496,266372,123936799,123936773,123936769,177475621,123936771,177475593,141824003,45507416065,123936842,123936793,123936776,123936769,123936790,10467961536516,10467961536634,10467961536547,10467961536601,10467961536531,10467961536513,10467961536601,10467961536561,10467961536531,10467961536521,10467961536532,10467961536537,2682143778078747,2682143778078721,2682143778078933,2682143778078804,2682143778078728,2682143778078721,2682143778078871,2682143778078762,2682143778078728,2682143778078721,2682143778078724,2682143778078870,2682143778078793,2682143778078721,2682143778078755,2682143778078753,2682143778078721,2682143778078750,2682143778078771,2682143778078721,483514,40890335233,204806,204801,692253,552960,135169,10490277330945,204806,204801,552987,177414175,552994,552988,552989,692226,2984664935497730,552961,204805,204801,204801,692260,552961,2984664935497729,70389762,552961,2984664935497729,9308875132930,2984664935497730,552961,204804,266248,552961,552976,36362784776,123998239,123998213,123998209,552966,266244,552961,177414164,36362784776,177414177,123998211,177414153,552961,266245,141824001,36362784790,123998242,123998210,553035,266247,552961,552988,552980,36362784774,123998210,552961,552989,552969,552970,552999,552972,552969,552977,553065,552974,552970,552972,552969,552977,553009,552986,552994,553005,552972,552969,552977,552993,552971,552975,553112,552977,552969,552977,552968,552975,553037,552991,552977,552988,2965886497521809,2965886497521787,2965886497521667,2965886497521713,2965886497521689,2965886497521666,2965886497521739,2965886497521696,2965886497521685,552991,552980,552970,552972,552969,552977,553009,552986,552987,552969,552977,552968,552975,553037,552991,552977,553266,552991,553001,552977,553036,552991,552983,552989,552988,552986,552988,552982,552989,692226,204804,204803,266245,141824001,36362784779,692273,692234,266246,141762561,36362784785,692253,692234,141762561,266247,141824001,692253,692234,36362784770,123998210,692250,692237,36023046148,692226,36023046147,2965886497521814,2965886497521787,2965886497521667,2965886497521713,2965886497521689,2965886497521666,2965886497521739,2965886497521696,2965886497521685,692255,764074223523135490,764074223523135491,692537,692270,692263,692234,692243,692238,692305,692248,692234,692239,692242,692246,692237,692236,692312,692241,692238,692251,692237,692236,692246,692280,692237,692261,692262,692264,692237,552961,204806,204801,266247,552961,692249,692237,552961,36362784776,123998210,552961,2685511032438786,552997,553001,552977,2965886497521695,2965886497521685,552961,552991,692225,2965886497521699,2965886497521685,692225,764074223523135490,764074223523135491,692240,552979,2685511032438789,692270,552961,764074223523135489,552989,552989,692226,692259,692237,552961,692254,552961,10490277330956,204806,204801,692258,483329,548865] = 1238050092875776 := by decide +kernel
def c12 : K 1238050092875776 [16947,8474,135600,135601,67801,33901,16951,2119,265,133,67,17,9,5,3] [135175,135169,204806,204801,204802,204801,204803,204801,552961,483329,70389762,204807,552994,483329,70389766,552987,483329,70389766,36309176353,483332,552961,483329,204803,553008,483329,45435981843,552974,483329,45435981830,483375,552961,483329,204804,483400,483406,483406,483506,552961,483329,204807,552989,483329,552993,483329,483381,552961,483329,204825,204805,552991,483329,483392,552961,483329,204827,204804,483391,141762585,141762581,141762583,141762577,141762589,483330,552989,483329,204806,204801,692225,135172,135169,135171,204803,204801,204804,204801,483329,70389762,70389763,204804,483410,692225,70389766,483357,70389766,692244,692264,31745773571,692228,483329,204805,36309176348,692376,36309176326,692262,692264,692237,36309176327,692243,36309176324,692251,692245,36309176326,692254,36309176321,483340,204807,483385,177414164,177414176,483329,483391,483486,692253,204803,204804,692243,483347,692259,692252,692259,692237,483329,204831,204803,692259,692238,692263,692245,123936811,123936776,123936769,692231,692254,123936771,692228,692245,692245,123936769,692258,483329,204806,204801,552961,483329,274432,135171,274433,552993,483335,548865,483357,483342,483329,552967,483329,552982,483329,274438,45434998800,552961,483339,548865,483385,483349,483338,483329,552966,483329,552991,483329,274438,159711245,483366,483355,483333,483329,159711251,141832208,141832203,141832207,157614087,141832194,141832204,141832201,141832209,141832241,483329,483378,552961,483329,274438,553013,552973,483332,548865,69406733,45435981840,552961,483339,548865,483385,483349,483338,483329,552966,483329,552991,483329,177344513,274438,2983542570418191,177344513,177344530,2965881664897026,483329,177344541,483331,177344521,177344545,141832193,177344527,141832210,141832201,141832209,177344513,177344540,177344531,141832193,483329,177344530,177344544,483329,552961,483329,274438,177344563,552961,177344530,483329,548865,69406733,159711245,483366,483355,483333,483329,159711251,36308193296,36308193291,36308193295,157614087,36308193282,36308193292,36308193289,36308193297,36308193329,483329,483378,45434998789,159711247,45434998785,45434998802,2965881916555266,483329,45434998813,483331,45434998793,159711250,11649899761678,11649899761739,11649899761732,483329,483389,274438,159711246,45132087297,11585440776216,483329,483358,483330,159711256,45132087297,158662659,11489642872854,11585440776194,157614098,157614099,157614084,157614082,2965895606763588,2948216481185827,2948216481185820,483333,483388,274438,159711258,45132087316,158662659,2964782153269249,11585440776194,157614104,157614091,157614086,11585172340829,11585172340742,11585172340749,11585172340743,195603004662226419715,124006427,124006410,124006401,159711239,124006434,45132087300,45132087297,158662659,2947121247748143,2947121247748110,11585440776195,124006401,195603004662226419715,483482,274438,159711280,158662682,483375,483359,483336,483329,552967,483329,69406733,45434998803,274456,483385,141832211,141832213,141832215,141832209,141832221,483330,552983,483329,274438,553008,483329,692225,135171,274433,135172,69406727,274438,692239,483329,159711268,692225,158662659,692225,11658847387650,157614101,157614096,692225,2984664971411458,11658577903619,483329,692240,483347,274438,692245,159711240,692225,36308193281,11658847387650,36308193305,157614093,36308193282,157614082,692225,2984664971411458,36308193281,692259,124006403,692233,159711234,692225,158662659,692225,11658847387650,124006401,11658577903619,692255,692252,692259,692237,483329,274438,159711283,692225,158662676,692225,11658847387650,483329,11658577903639,692231,483331,692228,69406728,69406725,692245,159711240,692225,36309176321,11658847387650,36309176345,157614093,36309176322,157614082,692225,2984664971411458,36309176321,692259,31744790531,692233,159711234,692225,158662659,692225,11658847387650,31744790529,11658577903619,692255,692252,692259,692237,141692929,274438,9308874149890,141692951,141692957,692226,692254,692237,141692929,692249,141692929,274449,692252,692257,159711234,692225,141692929,11658847387650,141692945,157614102,141692930,692226,2984664971411458,141692929,483329,69406730,69406723,36308193305,692252,483329,274438,692254,692258,483329,552961,483329,135174,274433,135169,69406727,204829,270337,52563975,274433,70459399,692264,552961,692244,483329,548865,622593,688129,552961,618497,483329,548865,344065,65544,344065,135175,344065,204806,204802,622593,552961,483329,5790455955458,204807,622633,552961,483329,204803,88285189,553006,483329,622593,552961,483329,344065,204806,135171,344065,135172,177274881,204803,552961,483329,5790455955458,204807,553030,483329,177274881,204804,88285188,177274936,483329,552961,483329,344065,204806,622593,552961,483329,22618898434,135174,70320129,88215576,552972,483329,622593,552961,483329,70320148,88215557,552977,483329,88215557,40872509441,40872509451,36327002114,483332,552961,483329,622610,552961,483329,70320134,88215553,22080061458,552972,483329,552987,483329,483375,552961,483329,70320151,11635671629837,552969,483329,195601821381556502543,483365,552961,483329,70320152,2983546882031623,2983546882031630,483352,36309106707,36309106709,36309106711,36309106705,36309106717,483330,552983,483329,70320134,553008,483329,622593,552961,483329,622633,552961,483329,70320134,552994,483329,622593,552961,483329,135196,45435912193,88215557,45435912193,22080061454,22080061444,45435912224,483329,40890404870,40890404877,10394442858516,483329,40890404869,2683311488172034,10477124063277,10477124063233,2665650582650882,483330,11635671629856,45184319490,45435912211,483329,45435912193,764069614736965651,764069614736965634,483352,763788144055287816,764073123490496513,45184319490,764073123490496515,2947125542649896,2947125542649871,483331,40890404886,45435912198,763791648513785859,40890404869,11645337272321,40890404886,483335,45435912198,40890404865,552961,483329,22080061457,552994,483329,45435912213,552979,483329,45435912198,2983546882031618,483360,552961,483329,622621,552961,483329,344065,135174,135169,344065,622648,552961,483329,204801,52563976,5794785460239,344074,552972,483329,622593,552961,483329,5794785460226,22349414409,552972,483329,344069,552977,483329,344069,141901847,483332,552961,483329,622593,552961,483329,5794785460230,622620,552961,483329,344065,204807,5794785460226,22349414404,45400457217,344069,141901857,483329,552961,483329,5794785460227,22349414404,22349414404,45400457248,483329,159588353,344069,2683311757524994,159588382,124076034,124076033,2665650852003842,483330,552961,483329,5794785460230,22349414404,552994,483329,344065,622593,552961,483329,204807,5794785460230,5794785460231,344084,52563970,135174,204807,2978874226966530,11635940982801,552969,483329,11635940982785,344069,176422914,483344,552961,483329,2978874226966531,11635940982792,195529764887030071297,483352,11635940982785,195529764887030071298,344069,50074296256404185481219,174391322,124076035,175374340,174391297,175374337,483329,552961,483329,2978874226966534,11635940982803,552979,483329,344065,204807,159518721,2978874226966532,11635940982787,159518721,141762561,344069,763491413389279234,483329,2978874226966534,11635940982787,159518721,159518740,483335,344065,552961,483329,204807,2978874226966534,2978874226966535,344086,622593,552961,483329,52563974,135170,204807,622636,552961,483329,204807,88215553,344065,692225,622593,552961,483329,274433,339969,65543,274433,339969,135174,274433,339969,18037669924,344065,135175,344065,52494342,22618968066,52494343,344093,274433,339969,204801,270337,335873,135169,200705,266241] = 36028797018963968 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 21952 [] c :=
  Cov.closed (cv w c0 (cv w c1 (cv w c2 (cv w c3 (cv w c4 (cv w c5 (cv w c6 (cv w c7 (cv w c8 (cv w c9 (cv w c10 (cv w c11 (ce w c12)))))))))))))
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((21952 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G44444333333

namespace G43333333333
def cls : Cls := mkCls 11 [3,3,3,3,3,3,3,3,3,3,4]
def K := ckG cls 6020 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [256,514,1030,65984,263940,527882,4223064,4223065,2111533,1055767,131971,32993,16497,8249,4125,2063,129,65,33,17,9,5,3] [483347,274437,483329,31781564421,483332,344068,483329,413711,479233,274436,413697,479233,31512145925,413700,483329,344065,409601,475137,204807,274439,274433,413703,106250248,344065,274439,40926126081,106180614,40926126084,344068,344065,274451,274433,344070,344065,106180610,344071,344075,344066,344082,344065,274436,274433,274433,106180610,106180609,344069,344086,344065,413697,274437,413697,413711,413728,413710,274452,413697,274434,105197574,413700,274451,413697,274433,105197573,344080,409601,88354821,413697,106250245,622609,204805,204801,123936770,274437,274433,344068,344065,106180610,344069,344073,344086,344065,413697,274437,413697,413709,466963,105197577,413710,274451,413697,274433,105197573,344078,409601,88354821,413697,106250245,466953,483329,204806,483329,274437,483329,2684424941600769,622593,8136080760834,2684424941600770,344067,10412662849538,622606,483329,2684424941600769,274435,483329,274434,344067,8136080760834,344069,344085,124076034,483329,344068,622593,31781494786,274436,106110977,106110990,106110990,622610,106110988,622602,274450,274434,274434,31242657800,124006418,31242657802,40926195737,31242657803,622630,483329,274436,274433,483329,622625,344065,88354822,344074,8140410265603,31512010754,8140410265604,31512010754,483338,622593,344069,8140410265604,8140410265605,483340,88354818,274436,344069,124133380,483339,344069,124133380,8140427239432,124076035,483339,622593,88354820,274434,344069,622617,344069,124006401,483329,204804,483329,204802,274436,483329,274433,8136080760834,27182505986,483329,344068,31781494786,106110978,274435,40908300289,124006402,2083945062932487,483342,274436,274433,483329,2083945062932487,344076,31512010756,88354819,274435,344069,2682152689016836,2682152689016837,483337,88354820,274434,344069,123084807,344076,124006401,483329,622593,413697,479233,204805,413697,479233,274436,413697,479233,27200266262,483329,274437,483329,88285188,31781564418,88285189,483345,413697,479233,344065,409601,475137,274433,339969,405505,135170,141623297,204806,204801,159518721,274436,413700,106250245,274442,31744790530,141623299,344067,344065,141623303,344068,344075,344066,141623311,159518721,274435,274434,36309106690,106180611,9304311660546,344069,344086,344065,141623297,159518721,413697,274437,413697,174696692449163804675,413706,141623307,159518738,141623297,274434,413697,274435,105197574,413700,141623312,159518721,141623297,344065,409601,88354821,413697,106250245,141623314,159518721,204805,204801,204801,274439,274434,344068,344065,106180611,344069,344073,344086,344065,141623297,274436,274433,106180610,344069,413712,274437,413697,174696692449163804675,105197577,413710,141623312,274435,413697,274434,105197574,141623310,344065,409601,88354821,413697,106250245,204826,123867137,141623297,274436,274433,274433,344067,344073,123867140,141623311,344068,31763599362,123867137,141623297,274439,2682148358393858,123867171,123867177,141623297,274435,274434,274433,31745773595,31745773604,141623297,123867137,141623297,344065,88354822,344074,36326932497,123867146,141623297,123867137,88354819,274435,344069,123867153,344069,36309106689,31763599380,36309106689,123867137,141623297,123867137,204805,40926056449,274437,274433,36291280897,40926056449,27182505987,40926056449,344068,9299730432002,40926056449,36291280911,344068,10477124063235,40926056461,36291280897,274435,274433,274434,344067,27182505987,686631079546851329,344069,344085,344084,344067,344068,40926056449,106110979,40926056449,274434,274435,9304310611971,40926056449,40926056485,274436,9304293834753,9304293834766,9304293834767,9304293834832,274434,274434,274434,401417,10477106237458,10477106237476,274484,274434,274433,10477106237443,10477106237475,40926056496,274436,274433,274433,40926056481,344065,88354822,344074,401412,401416,40926056487,344069,401413,10477124063253,10477124063242,40926056465,88354818,274436,344069,401413,10477106237451,344069,401413,344114,10477155520523,40926056449,88354820,274434,344069,344102,10477106237441,40926056449,204804,204802,204801,36291280898,274436,274433,274433,27182505987,2381903837593602,344069,344068,106110979,106110977,9304293834754,274435,274434,274433,274521,274433,174696692449163804675,274510,274433,274434,274467,274433,274433,344095,88354822,401422,36341612546,401413,401409,36341612546,344102,401413,36341612546,344089,401413,401409,2630337395097610,344094,88354835,274435,344069,401413,344092,88354830,274434,344069,344091,88354840,274433,344069,141623297,204805,204801,204801,274436,274433,27182505986,344069,344066,106110978,106110977,274435,106110977,106111001,274482,274433,174696692449163804675,141623329,141623342,274434,274433,274435,141623327,274435,274433,274434,141623326,344065,88354822,401420,401409,401420,401409,141623297,141623325,344069,401411,401409,141623297,2630337395097610,141623312,344069,401412,2630337395097610,141623320,344069,141623314,88354824,274436,344069,401412,141623320,344069,88354838,274435,344069,344090,141623315,88354821,274433,344069,413697,204806,413697,2665659961049091,274434,413697,274435,141623316,274435,413697,274434,36309106728,141623303,27200266242,274438,88285190,88285187,141623297,88285194,2647998787092489,2647998787092484,141623303,2647998787092489,2647998787092481,88285189,2647998787092488,2647998787092484,2647998787092489,2647998787092489,9299730432001,2647998787092489,2647998787092481,141623302,88285189,274435,274435,106242051,141623297,106180612,105193481,141623382,141623328,274436,274434,106242051,106242052,106180611,105193481,106180623,2683260804136966,106180612,105193506,9304311660559,9304311660567,9304311660559,9304311660571,159846438,9248525385751,141623308,413697,274437,413697,141623322,204803,413697,204803,274435,413697,274434,141623333,27200266242,88285187,274436,274434,106242051,106242052,106180611,105193478,106180612,105193497,9304311660548,9304311660557,105193506,141623323,413697,274437,413697,204825,413697,204802,274435,413697,274434,274458,413697,274433,36291280897,27200266242,88285186,274436,274434,88285188,106180611,88285189,6963286384645,88285207,274437,274433,106242052,106180610,105193478,105193475,9299730432021,413697,274437,413697,159846422,141623300,344065,409601,204805,344065,409601,26930847750,344069,413697,274433,339969,405505,622593,135174,135169,622593,204805,204801,31728013314,274437,274433,106180610,156322287444468891651,413697,274437,413697,174696692449163804675,105197577,274449,413697,274433,344065,409601,88354821,413697,106250245,123867151,622593,204804,123867137,274437,274433,175926474214598705154,27182505987,45018803874706098421762,123867137,344068,106110979,274436,274434,45037177998235816624130,45037250618779807973379,11524813792790150181617675,123867150,274436,274433,274433,344082,88354822,401420,401416,123867147,344069,401413,11529536159273011236765703,123867145,88354820,274434,344069,344082,31745773569,123867137,204806,204801,2684424941600770,274435,274433,27182505986,10412662849538,344067,622593,106110978,686932432151248898,274434,274434,610633935345549315,11524813792790150181617674,622606,2385288790933507,274434,274433,274435,622653,274436,274433,274433,344065,88354822,401420,622605,401412,11529536159273011236765703,622603,344080,401411,401422,11529536159273011236765703,622612,344069,11529536159273011236765703,622601,344069,687177480755413004,622601,88354818,274436,344069,401412,2647994022625290,344077,344091,45035876158876411166732,622597,88354820,274434,344069,40954757133,88354822,274433,344069,204804,204801,204802,274436,274433,27182505986,344069,106110978,106110978,274435,40908300289,11524813792790150181617676,274450,274433,174696692449163804675,156322005969492180994,274465,274433,274434,274453,274433,274433,344065,88354822,401419,401410,401420,401410,401412,11529536159273011236765703,344088,401412,11529536159273011236765703,344077,11529536159273011236765703,344076,2630337395097610,88354823,274435,344069,344082,88354833,274434,344069,88354832,274433,344069,622593,413697,204806,413697,2665659961049091,2665659961049089,622593,274436,413697,274433,2684355953688577,27200266242,2647998787092483,274435,274435,106242051,106242052,106180612,105193481,10343742046213,40908369924,462865,105193481,6971689795628,687192934618431507,462866,159846401,462855,687195141895749641,622597,274437,274433,106242052,106180610,105193481,106180612,622600,40954757133,687195141895749648,622598,687195141895749639,622597,687195141895749641,413697,274437,413697,462862,622593,204806,413697,204803,274435,413697,274434,274453,413697,274433,27200266257,88285187,274436,274434,40890474500,106180611,40890474501,6963286384646,40890474514,274437,274433,106242052,106180610,105193479,40907382787,105193491,413718,274437,413697,462862,159846401,622593,204805,413697,204801,274436,413697,274433,27200266242,88285185,274437,274433,106180610,88285189,413697,274437,413697,45035876158876411166737,622595,344065,409601,204805,344065,409601,26930847750,344069,413697,274433,339969,405505,483329,135175,483329,10486034792449,622593,31781425154,10486034792450,204803,204802,204802,274434,274434,40674328578,175926759134743363599,274442,274434,31745908739,159588377,40674328578,274435,274433,40926126081,40674328577,40674328577,88285187,88285186,274436,40674328578,88285187,88285186,31511023638,31511023619,40674328578,88285189,124129283,40674328600,274437,8131517358083,40890474498,31762685954,40890474510,40890474499,31511023637,31511023618,31511023619,31511023622,40890474510,124129283,31477600264,40890474509,124129282,40890474522,11524813864282612456030221,40674328579,274436,274434,10477124132868,10477124132866,40674328587,31511023628,10477124132868,40674328588,31511023622,31511023620,682411171098198023,31511023620,40134508551,40674328578,40674328578,10477124132869,30939680775,45037250338477693075475,10477124132896,10476300144647,2385275638579231,40674328578,40674328578,40674328577,274438,31512006667,40674328590,31512006666,31512006658,682411171349856262,31512006664,31512006657,682411171349856262,40674328578,40674328578,274434,274436,124129288,124129306,31191339021,9317530009606,9317530009603,274442,274435,124129288,10412681658386,10476551802893,10412681658373,10468012265481,10412681658378,40674328579,40674328578,622593,483329,10486034792449,344065,204806,344065,8140410195969,483329,204802,344065,204804,87302150,344069,124129283,124129294,483346,344069,124129284,8140427235336,124076035,9317530009603,483336,124129291,9317530009610,483331,9317530009603,87302151,87302148,124129283,124129294,156322551335916470280,483336,159588353,344069,2665650852003842,8140427235336,124076035,159588357,2665650852003847,483330,124129291,40018577943635296321550,159588353,483331,159588357,87302152,87302147,124129284,8140427235336,31762685955,9317530009603,40889491467,2665651103662082,8140427235336,10477123149827,10477123149832,2665651103662090,10412663832579,10412663832578,124129291,10412663832597,483330,622593,10486034792450,483329,274433,339969,70459398,344065,88354822,124129291,622606,483331,10486034792453,622594,135173,483329,135170,204804,483329,204802,274436,2082836675039234,8136062865410,27164610562,274435,274434,124006402,533489936111046662,483329,274436,274433,344065,8067074953220,88354819,274435,344069,2064076241244166,483329,344069,483340,88354820,274434,344069,483329,204805,483329,204801,159518721,8136062865410,27164610562,274434,274434,124006403,533489936111046662,159518721,483329,274436,274433,344065,8067074953220,88354818,274436,344069,2064076241244166,483329,344069,483340,159518721,88354820,274434,344069,483329,31781425154,106041346,204803,106041345,123936771,274435,274433,10476836818945,274451,274433,274433,88285187,88285186,274437,8131517358083,335876,124067843,106041345,2682148106735624,106041348,31763669006,274436,274434,335876,335874,335877,27182370819,10476585160710,27182370820,533207357294317578,10476585160711,8062798008325,10476585160723,10476585160707,274447,274433,27182370818,2083945061879816,106041354,274437,274433,533207357294317583,204806,40908230657,123936770,40908230657,274436,274433,274433,88285187,88285185,40908230657,31763668994,274436,274434,31763668997,10472542834692,31763668997,10472542834692,533207357294317578,31763668997,31763669009,274447,274433,10472542834690,2083945061879816,40908230674,274437,274433,533207357294317583,40908230658,483329,204805,204801,483329,274436,274433,88285186,483329,274437,2065175769518084,88285189,88285198,8067074953229,274434,274436,2064076241244170,10477155782658,2064076241244177,483334,274435,274435,2064076241244170,31795318785,2064076241244177,483338,274436,274434,483345,344065,31511941124,204802,344065,8140410195969,483329,204803,344065,2682152688947201,483329,204804,344065,204802,87302150,344069,124129302,87302151,87302148,123936780,8062798008333,5803375726593,2679815654477826,483335,274433,339969,70459398,344065,88354822,124129291,397314,483331,483333,159780865,622593,413697,479233,135174,413697,479233,204805,413697,479233,274436,6963268358146,483329,274437,31781564418,413697,479233,27200196610,483329,204804,88215553,31781494786,533489936094203910,88215557,106110977,483329,413697,479233,274433,8067109490691,70459396,204803,274438,6967597862917,26930712577,413697,274438,123936769,6967597862918,123936769,413697,483329,413697,344065,409601,475137,274433,339969,405505,204801,270337,335873,552961,618497,65543,552961,618497,135174,552961,618497,204805,2383067487600642,413697,682408950315024387,344065,409601,88354821,413697,106250245,9308839477258,622593,204804,204802,40943951874,106110979,10481705361410,682408950315024387,274436,274433,274433,344065,45037178281978519289860,88354820,274434,344069,88354829,274433,344069,552961,618497,413697,2665659944271875,204803,413697,204803,274435,413697,274434,552973,27200266242,88285187,274436,274434,40890474500,106180611,40890474501,40890474509,552961,413697,274437,413697,622606,552961,344065,409601,204805,344065,409601,26930847750,344069,413697,274433,339969,405505,36362584066,622593,135173,123797505,40943882242,204804,204801,141692929,274436,6958721798147,27164610563,10472525074433,141692929,274435,274434,31745703938,123797505,141692929,344065,45037178281978519289860,88354819,274435,344069,123797513,141692929,123797505,622593,106041347,622593,204803,106041345,123797505,274436,274433,274433,175921953022785290242,88285188,686929051744669698,123797505,274437,274433,335878,27182370818,11529536231610980722999303,123797513,106041345,123797505,10481705291778,204803,36344827905,31727878147,274435,274433,10477088342017,36344827917,88285187,36344827905,274437,2081668443734019,36344827905,40890474501,8131499327499,274436,274434,335877,9304311730179,2682143778078725,2682143778078734,274444,274433,9304311730179,11529536231610980722999302,11529536231610980722999312,36344827911,274437,274433,622606,123797505,204805,204801,204801,2684355953688578,88285186,88285185,274437,156250515796736999428,88285189,622599,610353577311993860,274434,274436,673366437889638410,673366437889638414,123797507,622593,274436,274434,123797518,344065,175926477663960694788,204802,344065,2365420003786755,175926477663977472002,682128588271648771,123797505,622593,204804,344065,204802,2647994492125186,87302151,87302148,31727878153,45018799356817148477453,622594,123797508,274433,339969,70459398,344065,88354822,397324,622593,40944144387,622594,552961,618497,413697,10412734087171,135172,413697,9313222459393,552961,27200196610,9313222459394,204803,40890404865,36093100034,1783705087774728,26661359620,26661359619,36344897544,40890404880,10472021823490,40638812162,687210526721314822,36344897546,36093100034,36344897537,36093100033,552961,413697,9313222459393,274433,26930712581,70459394,204805,274438,6967597862915,26930712578,413700,6967597862919,26930712578,26930712579,141832196,6967597862917,26930712578,413710,552961,9313222459394,413697,70459395,204804,274438,2680979876614148,10472291176451,10472291176450,175853838355023532033,175853838355023532034,2680979876614149,10472291176451,413709,274438,141762561,2680979876614149,10472291176449,141762561,413697,274438,9239869325314,9239869325314,413697,552961,9313222459394,413697,622593,552961,344065,409601,135174,344065,409601,686931337004777473,22618968066,413697,2666763837833218,344065,409601,274433,339969,405505,204801,270337,335873,483329,548865,614401,413697,479233,544769,344065,409601,475137,274433,339969,405505,204801,270337,335873,135169,200705,266241] = 36028797018963968 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 6020 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((6020 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G43333333333

namespace G433333333
def cls : Cls := mkCls 9 [3,3,3,3,3,3,3,3,4]
def K := ckG cls 1200 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] [344091,88354820,204808,274437,274433,274439,274439,274447,274433,483329,204803,204801,88285186,274436,344075,204804,344065,344074,483335,2083945027076103,87302154,344073,483339,204802,344065,204802,87302149,483337,274433,339969,70459396,344065,88354820,135185,105971713,204804,204801,123867137,274434,105971722,123867146,274435,27182301186,105971713,123867137,204803,204801,204801,274439,105971723,274435,204805,88215553,105971713,88215570,105971713,204803,31763599361,31763599370,31763599370,27164475398,31763599394,204802,204802,204801,27164475394,105971734,204803,204801,204801,274452,70459397,105971738,274436,105971723,274436,7998119477264,27182301189,105971719,70459394,204803,274436,105971731,70459395,204802,274436,274449,27164475393,105971713,483329,135172,135169,483329,204803,204801,22601207810,274436,88215554,483329,204802,88215553,533472270641004553,204812,204801,2083945027076098,483348,204802,204801,204802,483340,274433,70459397,331785,483329,331783,124063745,483329,7998119477253,483334,274436,331779,7998119477253,483333,274436,2083876072718343,70459395,204803,274436,274444,483335,70459396,204801,274436,344065,135173,344065,8140410126337,483329,22618968066,8140410126338,204803,204802,88346626,88346627,31511871490,87298055,31763669001,31763669000,31511871498,31511871490,483329,344065,8140410126337,135171,344065,135170,204802,344065,204802,204812,344065,204801,123867137,22618968066,70389762,204803,204802,70389763,88285187,70389764,31761567748,70389770,204804,204801,31745773571,88285186,31745773573,87298050,31745773578,344065,204804,344065,483339,274433,339969,135172,274433,339969,22349549573,274436,344065,204801,270337,335873,413697,479233,65541,413697,479233,135172,413697,479233,204803,1782596699881474,6963250462722,483329,204802,204802,31781494786,413697,479233,274433,2065180029747203,70459394,204803,274436,413700,483329,413697,27200126978,483329,135171,88145921,31781425154,204802,204801,106041345,483335,70389763,483329,204804,2082836658196482,88145921,70389764,8136080625669,204803,204802,27182370820,22601072643,27182370820,27182370824,483331,88145921,204804,204801,413704,479233,274433,8067109421059,135170,274433,6967597793281,413697,483329,413697,204801,270337,52563973,274433,70459397,344073,409601,475137,274433,339969,405505,204801,270337,335873,135169,200705,266241] = 68719476736 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 1200 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1200 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G433333333

namespace G44433333333
def cls : Cls := mkCls 11 [3,3,3,3,3,3,3,3,4,4,4]
def K := ckG cls 11760 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [256,514,1030,65984,263940,527882,8446128,16892258,16892259,4223065,2111533,1055767,131971,32993,16497,8249,4125,2063,516,1034,66240,264964,529930,8478896,33915588] [483353,413700,479233,106250244,483329,124145668,274448,344079,344065,344065,413697,106250247,344066,413700,106250254,344065,413700,622593,688129,483329,274437,483329,344069,483329,344066,622606,31781564418,344070,344066,45471772675,124076035,45471772676,45471772686,622593,483329,344068,483329,692240,622593,413697,479233,274436,413697,479233,31512145925,413700,483329,344065,409601,475137,204807,274438,344079,344065,413697,106250247,344066,413700,413710,106250244,344065,274437,274433,159588353,344067,159588360,344066,344066,344072,344065,159588353,413697,106250246,344067,413700,413710,159588353,106250244,344065,692225,274438,123936769,344070,344065,344065,344090,344065,31763668999,123936801,344068,344065,274447,40926126081,344069,344065,344066,40926126094,106180611,40926126081,344068,40926126084,45471772676,344080,344066,405508,10477124132867,344100,344065,10477124132867,40926126111,344068,344065,692240,274437,274433,344069,344065,344067,344065,106180610,344070,45471772680,344077,344102,344067,344093,344066,344097,344065,692225,274436,274433,274433,344067,344065,106180610,106180609,344068,692241,344069,692272,344067,344066,344082,344065,413697,274437,413697,413710,413716,45470789661,413716,413711,45470789671,413707,413721,692245,274435,413697,274434,105197573,413700,105197599,105197571,413710,692241,274442,413697,274433,105197573,344080,409601,88354821,413697,106250245,692244,622593,688129,483329,204806,483329,274437,483329,344069,622593,8136080760834,344070,124076035,622616,483329,344068,274435,483329,274434,177414145,344067,8136080760834,344069,177414172,344068,124076034,483342,344068,622593,31781494786,274436,106110977,106110990,106110998,106111001,622613,106110988,622608,274447,45471703041,124006403,45471703041,31242657802,31242657794,40926195722,11644834226198,45220110338,40926195732,45471703044,40926195713,31242657803,45471703077,2983556044627970,622608,483329,274436,274433,483329,622622,344065,88354822,344074,8140410265602,31512010754,483331,8140410265609,31512010754,31512010754,159727623,8140410265604,31512010754,483344,622593,344069,8140410265604,8140410265605,483337,88354818,274436,344069,2981219851771907,11645103579140,195530365366980386817,195530365366980386818,2981219851771908,483345,344069,159657985,2981219851771908,11645103579137,159657985,483329,344069,2981219851771908,2981219851771909,483339,622593,88354820,274434,344069,622614,344069,124006401,483329,692225,622593,413697,479233,204805,413697,479233,274436,413697,479233,27200266261,483329,274437,483329,88285188,31781564418,88285189,483344,413697,479233,344065,409601,475137,274433,339969,405505,135169,204807,274438,413702,106250247,344066,413700,274446,344072,344066,344065,413697,106250246,344067,413700,106250252,344066,413700,692225,274438,344075,344065,344077,344090,344066,344094,344065,274436,274434,344068,344066,344065,344085,344065,344067,344065,106180611,344070,344065,45471772678,45471772680,45471772686,344070,344087,344102,344067,344093,344066,344097,344065,692225,274437,274433,106180610,344070,344067,344077,344066,692239,274436,274433,106180610,344069,692252,344067,344066,413710,274437,413697,413710,413718,45470789654,413718,413721,45470789662,413700,692244,274435,413697,274434,105197573,413700,413710,692241,105197580,105197571,274451,413697,274433,344065,409601,88354821,413697,106250245,204821,204801,159518721,274436,344069,2081668460711938,159518723,177414145,413697,106250245,413704,159518730,177414145,159518721,274438,31744790530,344068,11645336358913,344085,344065,344067,344065,344075,344065,344114,344087,344102,344067,344093,344066,344097,344065,159518721,274435,274434,274433,11576616882177,344068,344065,344066,344065,159518721,106180611,106180609,344068,106180612,106180630,344069,159518739,344067,159518751,344069,159518739,344081,344067,159518748,344068,344065,274437,274433,106180610,344070,344067,159518744,274435,274433,106180610,344069,344093,344067,344080,344066,159518734,413697,274437,413697,413710,413718,413721,159518741,413708,159518736,274447,413697,274435,105197573,413700,413719,105197592,105197571,40872579092,413700,40872579094,105197575,105197570,10472291176451,159518736,274436,413697,274433,344065,409601,88354821,413697,106250245,159518739,692225,204806,123867137,274437,274433,344069,344067,344075,344065,123867155,344081,31763599363,344078,31763599362,123867151,344068,692225,274436,274433,274433,344067,123867166,344080,123867185,692240,344069,692252,344068,31763599362,123867150,344068,274438,106110977,123867137,106110988,123867139,106110993,123867137,274435,2682148358393858,123867297,123867152,123867158,123867145,123867170,692225,274436,274434,11645337342053,11645337341979,692383,274435,274434,274433,692246,692254,31745773579,31745773582,31745773577,692236,692239,692250,31745773578,692252,692239,123867161,274436,274433,274433,692238,344078,88354822,344074,123867149,123867160,344069,123867146,123867142,123867145,123867174,344069,31763599390,123867148,692225,88354819,274435,344069,692244,692251,692236,123867146,344069,692246,692245,31763599363,123867153,88354820,274434,344069,692234,344078,31745773569,123867137,204805,40926056449,274437,274433,344069,40926056449,27182505987,40926056449,344068,344065,40926056495,344085,10477124063235,344091,10477124063235,10477124063246,40926056449,344068,274435,274433,274434,344066,344067,27182505987,686631079546851329,344068,344065,344142,344094,344093,344110,344066,344067,344068,40926056449,106110979,40926056449,274434,45471703041,40926056449,40926056463,40926056458,763790489662132250,40926056468,45471703044,40926056449,274436,274434,401420,401414,401451,401422,274738,274434,274434,401416,401414,401447,177610755,401411,401421,10477106237476,10477106237554,10477106237450,10477106237490,10477106237473,274526,274434,274433,401417,401411,10477106237463,10477106237453,10477106237450,10477106237490,10477106237473,10477106237441,40926056539,274436,274433,274433,40926056478,344065,88354822,344074,401411,401428,10477124063243,10477124063242,401418,10477155520554,10477155520518,40926056469,344069,401413,10477124063254,10477124063245,10477124063239,40926056457,88354818,274436,344069,401412,401438,10477155520550,10477155520517,344082,10477106237441,401413,177610763,10477106237469,344069,401413,177610763,344131,10477155520525,40926056454,88354820,274434,344069,344099,10477106237441,40926056449,692225,204806,204801,274437,274433,27182505986,344070,344067,274435,274433,27182505986,344069,177414145,344067,274436,274433,27182505986,344069,344066,344067,106110978,274436,106110977,106110990,106110986,106111006,106110995,274453,45471703041,45471703091,45471703088,274459,274434,274678,274433,274558,274433,274435,274582,274433,274434,274554,274433,274433,344065,88354822,344074,401410,401420,401430,344100,401411,401430,344112,344086,88354831,274436,344069,401411,401428,344097,401411,177610764,401421,344131,344089,88354834,274435,344069,401411,401427,344130,344099,88354844,274434,344069,88354830,274433,344069,692225,204805,204801,204801,274436,274433,27182505986,344069,692225,344067,106110978,106110977,274435,106110977,106111008,106110997,692240,692248,274449,274433,177483855,177483791,692363,274435,274433,274434,692245,692255,274446,274433,274433,344065,88354822,401420,401409,401421,401409,401418,344112,177483777,401411,401409,401421,177483797,177483787,344085,401411,401409,401412,344130,344099,692249,88354819,274435,344069,401412,692242,344076,692240,344075,692240,88354823,274434,344069,88354836,274433,344069,413697,204806,413697,274437,413697,274492,413697,274435,177414145,177414167,274454,413697,274434,159846421,45150048257,274464,413697,274433,27200266255,274438,88285190,88285187,88285188,88285194,88285288,88285287,88285218,274435,274435,45453877250,45453877251,45453877252,106180612,105193481,106180625,195530065131317170182,106180625,45453877269,45453877265,45453877269,45453877344,45453877257,45453877277,274436,274434,106242051,106242052,106180611,105193481,45470785559,106180643,106180624,159846428,105193486,45470785546,45453025318,11567473561699,159846411,45470785537,159846416,11567473561601,274460,274433,106242052,106180610,105193481,45470785538,106180612,413775,274437,413697,692248,204804,413697,204802,274435,413697,274434,692262,274439,413697,274433,27200266261,88285186,274436,274434,88285187,88285188,106180611,88285189,106180612,88285211,6963286384645,692246,88285192,274437,274433,106242052,106180610,105193478,105193475,105193494,692238,413714,274437,413697,159846422,692225,204805,413697,204801,274436,413697,274433,27200266242,88285185,274437,274433,106180610,88285189,413697,274437,413697,344085,409601,204805,344065,409601,26930847750,344069,413697,274433,339969,405505,622593,688129,483329,135175,483329,204806,483329,274437,2082836675039234,274435,2082836675039234,622593,8136062865410,274436,274434,622620,274434,274434,124006403,40926195771,622593,483329,274436,274433,344065,88354822,344074,483341,483348,159727626,483353,622593,344069,483338,88354818,274436,344069,483340,483359,483337,45217091586,483358,344069,159657985,159658005,483329,344069,483338,622593,88354820,274434,344069,483329,204804,483329,204802,177344513,274436,2082836675039234,8136062865410,274436,274434,11645337341990,177344567,274435,274434,124006402,177344531,483339,274436,274433,344065,88354822,483351,11654513692674,483341,45485527041,483338,11654513692674,483353,344069,45435981825,119934984,45435981834,483331,11654513692674,45435981843,483338,344069,119934984,40922124296,483331,45485527041,2963614242115586,483331,483368,344069,483338,177344513,88354819,274435,344069,119934984,177344518,177344534,483335,344069,483344,88354820,274434,344069,483329,622593,31781425154,204805,106041345,274437,274433,123936769,274447,274433,11645067923457,622606,274436,274433,274433,88285187,274438,88285190,88285187,622610,106041345,88285189,274445,31762685958,31762685955,335892,335904,106041383,763191109309632526,106041355,763191113587822593,195602421792517591042,106041348,622611,274438,31763668999,31763668994,622610,31763668997,31763669002,31763669005,10477124132884,10477124132877,10477124132871,622630,31763668997,31763669007,274443,274435,335875,335903,159658009,335877,27182370820,27182370853,27182370836,11571835506705,27182370830,50055773535050802663467,50055773535050802663431,10472542834700,11644816265218,11644816265218,11644816265219,10472542834689,10472542834703,50074220276916915933194,10472542834689,10472542834689,10472542834702,10472542834707,11644816265311,622623,274437,274433,27182370818,622613,106041345,274437,274433,204818,45471633409,123936771,45471633409,274435,274433,40926126081,274455,274433,274433,88285187,88285186,45471633409,274437,8131517358083,40890474498,31762685954,40890474513,40890474499,40890474510,45471633409,40890474501,31763669010,274435,274435,31763668995,31763668994,31763669006,31763668993,31763669011,31511023629,31763669000,2983555741650946,195377223115122872325,11640773939204,11640773939211,194224020144129380354,11640773939214,11640773939216,31763668997,10476300144648,194224020144129380359,31763668995,11576383115266,11576383115266,11576383115296,31763669021,31763669007,274444,274434,10477124132868,10477124132866,10477124132878,10477124132869,11640773939203,10477124132870,50055773535050802663431,11640773939201,50055773535050802663425,11640773939201,50074219996541400256514,10477124132876,11640773939204,11640773939216,10477124132872,10477124132885,274451,274433,11640773939202,45471633442,274437,274433,622613,483329,204805,204801,483329,274436,274433,88285186,483329,274437,622614,88285189,622612,274438,11645386887183,622593,31795318798,11645386887169,11576667410434,622597,622608,483329,274434,274436,31795318794,11645386887169,11576667410434,31795318799,11645386887169,159657985,483363,622593,274436,274434,483343,344065,204806,344065,8140410195969,483329,204802,344065,2981219851702273,483329,622593,204804,344065,204802,87302150,344069,124129300,87302151,87302148,123936778,5803375726606,2978882817232897,622593,483333,274433,339969,70459398,344065,88354822,124129291,622606,692225,622593,413697,479233,135174,413697,479233,204805,413697,479233,274436,6963268358146,483329,274437,31781564418,413697,479233,27200196610,483329,204804,88215553,31781494786,533489936094203910,88215557,106110977,483329,413697,479233,274433,8067109490691,70459396,204803,274438,6967597862917,26930712577,413697,274438,123936769,6967597862918,123936769,413697,483329,413697,344065,409601,475137,274433,339969,405505,204801,270337,335873,65536,135169,204807,274438,344082,344066,274446,274434,344068,344066,344065,106180611,344070,344065,45471772680,344079,344067,344077,344066,692239,413697,274437,413697,413710,45470789654,413706,692244,274435,413697,274434,105197573,413700,344089,409601,88354821,413697,106250245,204812,274438,344072,344066,344065,344075,344065,344089,344067,344077,344066,274450,274434,344068,344066,344065,106180623,344070,344065,405507,344102,344067,344090,344066,274445,274434,274433,344066,344066,344065,106180611,106180609,344068,344065,106180629,344069,344093,344067,344080,344066,413710,274437,413697,413710,413706,413726,413715,274453,413697,274435,105197573,413700,105197592,105197571,413709,274459,413697,274434,105197573,413700,344080,409601,88354821,413697,106250245,692234,204805,274438,31726895105,344070,344077,8131498344450,31726895115,344068,274436,274434,344068,344069,344067,344075,344065,344118,344082,344097,344067,344068,692225,274437,274433,344075,344065,344084,344067,692225,274436,274433,344094,692268,344069,692225,344067,274438,106110977,106110991,106110998,106111000,274447,274435,692585,274436,274434,692301,274435,274434,692275,692251,692239,274461,274433,692310,274435,274433,274434,692248,692239,692258,274449,274433,274433,344065,88354822,344074,344105,344150,344078,692231,88354819,274435,344069,692250,692236,692255,692245,692235,344085,692234,344078,88354835,274434,344069,88354827,274433,344069] = 387789375930368 := by decide +kernel
def c1 : K 387789375930368 [33915589,16957795,4239449,2119725,1059863,529932,8478928,33915716,33915717,16957859,4239465,2119733,1059867,264967,264968,529938,4239512,33916104,135664420,271328842,2170630744] [204805,204802,274436,10477087358977,344069,10477087358977,27182505987,10477087358977,344068,344065,10477087359023,344085,2682143777095683,344091,2682143777095683,2682143777095694,10477087358977,344068,274435,274434,274433,177414145,344068,177414145,344067,27182505987,344069,177414240,344069,177414172,344068,177414161,344082,177414145,344067,344068,274437,274433,27182505987,344070,344065,344111,344067,274435,274433,27182505987,344069,344111,344065,344094,344066,344067,274436,274433,27182505987,344069,344110,344065,344122,344066,344067,106110979,274435,106110977,106110990,106110998,106111001,106111007,106111011,106110987,106111008,106110995,274453,45471703041,45471703152,45471703119,45471703054,45471703057,45471703095,274460,274434,274546,274434,274619,274434,274678,274433,274558,274433,274435,274582,274433,274434,274554,274433,274433,344065,88354822,344074,401411,401423,401443,344107,401412,401442,344123,344086,88354831,274436,344069,401412,401440,344103,401412,177610763,401441,177610763,344131,344089,88354834,274435,344069,401412,401428,344144,344099,88354844,274434,344069,88354830,274433,344069,692225,204806,204801,106110978,274437,274433,274478,274433,274435,274481,274433,274434,344106,88354822,344074,401410,401411,344078,401411,344086,88354824,274436,344069,401411,344078,401411,344089,88354825,274435,344069,401411,344099,88354830,274433,344069,692225,204805,204801,106110978,274437,274433,177483814,692279,274435,274433,274434,692243,344075,88354822,401420,401411,344086,177483777,401411,177483786,344078,401411,344099,692234,88354819,274435,344069,401411,692240,344075,88354836,274433,344069,413697,204806,413697,274437,413697,274472,413697,274435,177414145,274463,413697,274434,274476,413697,274433,27200266242,274438,88285190,88285187,88285188,88285194,88285242,88285259,88285195,274435,274435,45453877250,45453877251,45453877252,106180612,106180627,106180628,45453877259,45453877267,45453877259,45453877303,45453877259,274436,274434,106242051,106242052,106180611,105193481,45470785561,45470785547,106180628,106180633,105193505,45470785538,274534,274433,106180610,413718,274437,413697,692236,204804,413697,204802,274435,413697,274434,692243,274458,413697,274433,27200266242,88285186,274436,274434,88285187,88285188,106180611,88285189,106180612,106180619,692240,88285192,88285204,274437,274433,106180610,105193479,413710,274437,413697,204825,413697,204801,27200266242,88285185,413697,274437,413697,344076,409601,204805,344065,409601,26930847750,344069,413697,274433,339969,405505,135169,135169,159449089,204805,274438,2080495648309250,344067,344066,40872509441,177344525,106180627,344078,10472542765070,10472542765070,177344521,344069,177344540,344067,344066,159449102,177344513,413697,274437,413697,413709,159449104,105197590,45435981840,413700,763789243566850050,159449104,177344513,159449089,344065,409601,88354821,413697,106250245,204820,31726895106,274436,31726895105,344069,40854683649,40854683654,344068,344065,40854683681,31726895105,344085,8131498344451,40854683672,31726895105,344068,274435,11645318463489,344068,11645318463489,344067,11645318463518,344080,11645318463584,344069,344094,344093,2981210939850754,11645318463502,344068,274437,274433,344075,344065,344111,344067,274435,274433,344094,344111,344065,344094,344066,344067,274436,274433,344122,344110,344065,344122,344066,344067,274438,106110977,106110990,106110998,106110999,106110998,106111001,106111008,106110986,274454,10472524939265,10472524939377,10472524939276,10472524939284,10472524939274,274447,274435,274433,194224018958465564673,40905015422,274950,274434,274546,274434,274619,274434,274678,274433,274558,274433,274435,274582,274433,274434,274554,274433,274433,344065,88354822,344074,344165,344165,344086,88354831,274436,344069,344141,10463448465425,344196,344089,88354834,274435,344069,40905015342,344138,344099,88354844,274434,344069,88354830,274433,344069,159449089,204804,204802,204801,11576598986753,274437,274433,27182505987,27182505985,344068,344065,159449129,344069,344066,159449089,274435,274433,27182505987,27182505985,344068,344065,344095,344066,344067,159449089,106110979,106110977,274434,106110977,159449112,106110991,159449108,106110980,159449110,106111018,106110988,159449108,159449117,106110980,159449096,274452,274434,159449118,159449191,274434,274434,159449326,274437,274433,159449115,159449177,159449118,274434,274433,274435,40872509513,40872509457,159449146,274436,274433,274433,344065,88354822,401421,401409,159449117,401413,401409,159449119,344077,401411,401409,401428,401409,40890335260,401413,401409,159449159,344069,159449110,344069,159449107,88354818,274436,344069,401412,401409,401430,401409,344107,40872509441,401413,401409,40872509468,40872509453,344080,344099,159449113,88354820,274434,344069,88354836,274433,344069,204806,204801,106110978,274437,274433,159449116,274434,274433,274435,40872509499,159449089,344065,88354822,344074,401410,401411,159449106,344069,88354827,274436,344069,401410,401411,344089,40872509441,40872509462,344069,159449098,88354821,274433,344069,204804,204801,106110978,274437,274433,274531,274433,274435,274497,274433,274434,344106,88354822,401420,401411,344086,401410,401411,344089,401411,344099,88354827,274436,344069,401411,344084,401411,344099,88354828,274435,344069,401411,344099,88354836,274433,344069,159449089,413697,204806,413697,274437,413697,159449108,274447,413697,274435,40872509479,159449102,274436,413697,274433,27200266242,274438,88285190,159449089,88285188,88285194,10467961536560,159449126,88285189,88285198,274435,274435,106242050,106242051,106242052,106180612,105193481,106180635,106180628,106180643,105193496,10472542765082,10472542765083,10472542765071,10472542765071,10472542765057,10472542765070,10472542765075,105193481,159449203,274437,274433,106180610,159449109,413697,274437,413697,204818,413697,204803,274434,413697,274435,274489,413697,274434,40854683649,274455,413697,274433,27200266242,88285187,274435,274435,88285186,88285187,88285188,106180612,88285189,106180612,106180632,88285201,6963286384645,10472004845582,6963286384657,88285228,88285198,274436,274434,106242051,106242052,106180611,105193478,105193475,10467961536513,10467961536524,106180612,10467961536541,10467961536532,274437,274433,106180610,105193480,413716,274437,413697,159449109,204805,413697,204801,27200266242,88285185,413697,274437,413697,344079,409601,204805,344065,409601,26930847750,344069,413697,274433,339969,405505,692225,135169,123797505,204806,204801,274437,344075,344065,274444,344080,177414156,274436,344090,344083,344065,274450,27181387778,11640772956173,123797565,274453,175777274884756013058,123797616,274459,194224018958465564674,123797688,274468,274434,274478,274434,31745703939,274481,274434,31745703938,123797546,274436,274433,344065,88354822,344074,123797528,123797524,344069,123797513,123797516,123797532,344069,123797511,88354818,274436,344069,123797517,123797523,344069,123797525,123797513,123797540,344069,123797511,88354819,274435,344069,123797525,123797518,123797544,344069,123797514,88354820,274434,344069,123797505,692225,204805,204801,204801,274436,692257,344069,692247,274438,27181387778,27181387777,692251,27181387780,123797529,692238,274448,175777274884756013058,123797745,692267,274436,274434,11645337272358,692279,274435,274434,31745703938,692243,123797515,274436,274433,344065,88354822,123797527,123797524,123797516,123797532,344069,177483777,177483795,123797507,177483801,123797514,344069,123797525,123797518,123797544,344069,123797514,692225,88354819,274435,344069,692240,692246,123797511,344069,123797520,88354820,274434,344069,123797505,204804,106041345,123797505,274436,274433,274433,88285214,88285185,106041347,8131499327490,106041348,8131499327491,106041361,123797505,88285188,88285185,106041350,123797505,274438,106041359,106041345,123797514,106041348,106041367,106041352,106041366,106041356,106041345,106041361,106041347,106041352,106041366,106041369,123797505,123797522,123797553,106041353,123797505,692225,274438,106041362,106041362,106041345,106041352,106041354,11645337272357,106041491,106041367,106041366,692231,274437,274433,106041360,692235,692248,106041348,31745703947,31745703950,31745703958,31745703945,692236,692247,692239,31745703946,692278,692234,106041358,692261,106041348,692235,106041364,123797520,274437,274433,692242,27182370818,692238,27182370820,123797520,106041345,123797505,204801,2682148340498434,274436,274434,274580,274434,274434,31745703987,31745703953,274534,274434,274433,10476869255189,31745703946,31745703962,31745703950,123797549,274436,274433,274433,88285198,274438,88285190,88285185,2682079352586255,2682079352586257,123797516,123797514,123797513,88285201,88285186,2682079352586242,2682079352586243,8131499327491,2682079352586244,8131499327491,2682079352586258,2680984119214083,2682079352586250,2682079352586262,88285203,88285185,2682079352586243,8131499327490,2682079352586245,8131499327491,2682079352586258,2682079352586250,123797505,88285188,88285185,88285206,2682079352586242,2682079352586242,123797507,2682079352586249,2682079352586242,123797507,123797513,2682079352586244,2682079352586242,123797520,88285189,2682079352586243,2682079352586242,123797507,2682079352586249,2682079352586242,2682079352586250,123797505,88285189,2682079352586244,2682079352586245,123797513,274437,274433,45453877252,123797548,123797523,45453877263,2981210940833829,45453877323,2981210940833825,45453877319,45453877249,2981210940833807,123797569,45453877252,45453877249,123797540,11576112513039,123797510,123797513,123797542,123797521,10476869255181,123797519,10476869255176,123797521,45453877253,45453877268,10476869255186,123797541,45453877253,45453877270,2981210940833826,123797521] = 388343846141952 := by decide +kernel
def c2 : K 388343846141952 [2170630745,1085315373,542657687,67832211,33916106,33916107,8479027,2119757,1059879,529940,4239528,16958116,67832468] [274438,335879,335921,335942,2981206410985482,335964,336011,274885,274434,335876,335917,177545233,31745704011,335876,31745703945,31745703982,335885,177545254,336023,177545238,2682070544548115,2682070544547881,274801,274433,335877,31745704027,335877,31745703945,177545242,31745704017,335892,177545251,2682070544548076,2682070544547881,2682070544548028,2682070544547922,123797901,274437,274433,335878,123797550,123797524,123797516,123797532,123797522,123797527,123797535,123797513,123797540,123797518,123797516,123797535,123797513,123797541,123797518,123797544,123797580,274438,123797523,123797505,123797515,123797526,123797505,123797515,123797516,123797547,274434,274436,10476869255179,123797514,10476869255191,123797506,123797505,123797522,123797513,10476869255192,123797531,274435,274435,10476869255191,123797506,123797522,123797518,10476869255194,123797550,274436,274434,31745703993,123797515,692225,204804,204802,274436,274434,274469,274434,177414159,177414157,274444,274434,274514,274433,31727878145,274444,274433,11645319446529,274445,274433,274434,274476,274433,274433,88285187,274438,88285190,88285187,88285197,88285186,88285205,88285216,88285223,274442,45453877253,8131247669251,45453877260,45453877264,45453877250,45453877333,45453877269,45453877273,274443,335878,8131247669250,335886,2981210689175554,335889,274790,335879,8131499327490,335886,8131499327489,335888,8131499327498,8131499327546,8131499327497,8131499327500,8131499327533,8131499327500,274440,274435,335875,335888,2981210940833793,335890,2981210940833915,2981210940833824,2981210940833847,2981210940833804,274441,274434,335876,335914,275049,274433,274611,274529,274436,274544,274435,274594,274434,274451,274433,692236,204804,204802,204801,274435,274434,8126952701954,692243,31727878152,274435,274433,31727878145,274455,274433,274433,88285187,88285185,274437,2081668443734018,88285187,88285186,45453877303,692283,88285189,692253,88285195,8131499327505,274436,274434,335876,335873,335887,8131499327505,8131499327500,2981210940833834,692353,8131499327493,692240,692246,692246,8131499327496,8131499327509,274451,274433,692302,692258,692238,692260,274451,177483846,177483781,692392,274435,274435,692244,692242,692235,692259,692254,692234,274449,274434,692239,274446,274433,123797525,204805,204801,204801,274436,274433,88285186,88285185,274437,692247,88285189,274451,123797569,123797528,692225,274435,274435,692252,123797507,692251,123797514,274436,274434,123797516,344065,204806,344065,344080,123797526,123797505,123797515,123797528,344069,123797514,123797505,123797515,123797516,123797542,344069,123797528,123797521,87302165,123797526,123797505,123797515,123797528,177414145,344069,123797517,177414152,177414160,123797507,177414176,177414149,123797514,344069,177414153,123797521,177414164,87302165,123797514,123797505,123797515,123797516,123797542,45452894212,123797517,45452894216,45452894224,123797507,123797562,344069,123797523,123797506,123797522,123797518,123797583,344069,31763529775,123797515,123797526,123797514,123797505,123797528,87302161,45452894234,45452894217,344085,344212,344078,123797542,692225,204803,344065,204803,87302150,344069,692250,692240,692242,692235,123797511,344069,692248,692249,31763529731,123797518,692250,123797507,40921071618,692230,692244,123797507,87302154,87302148,692248,692249,8131247669251,344082,692234,344078,692279,692229,123797514,204804,344065,204802,87302150,344069,692246,87302151,87302148,31727878151,123797527,274433,339969,70459398,344065,88354822,692249,135179,40925986817,204806,204801,274437,6958721798147,40925986817,344068,344065,274448,6958721798147,175777556364027559937,344068,344065,40925986829,27164610563,40925986817,274434,11640772956162,11640772956269,40925986930,40925986846,274436,274434,274486,274434,10477106167811,10477106167867,274435,274434,10477106167811,10477106167836,10477106167809,40925986817,274436,274433,344065,88354822,344074,10477123993637,10477123993613,10477123993607,40925986854,344069,40925986826,88354818,274436,344069,344188,10477106167809,10477106167838,344069,344078,40925986817,88354820,274434,344069,40925986817,204804,204801,204802,274435,6958721798147,175777556364027559937,344068,344065,274436,6958721798147,10477088342017,344068,344065,27164610573,686631074965553153,274434,11640772956162,11640772956209,11640772956185,195530365357817659486,11576348442659,195530365357817659405,274478,274434,274531,274434,274530,274434,274561,274433,274434,274433,274435,274433,274436,274433,344065,88354822,344177,344188,344181,344078,88354818,274436,344069,344131,344182,344078,88354819,274435,344069,344155,344084,88354820,274434,344069,88354821,274433,40925986817,106041345,40925986817,204803,45471633409,40925986817,274436,274433,274433,88285207,88285185,45471633409,274438,335878,335873,11640806445059,11640806445059,335921,335873,11640773939203,11640773939254,335886,335873,11640806445059,335950,335873,10477106167816,10477106167818,10477106167869,335888,335873,336055,335873,336052,335873,11640806445137,11640806445059,11640806445078,11640806445059,11640806445079,11640806445059,195602421852595683372,11640806445065,11640806445059,11640806445077,11640806445067,11640806445088,11640806445076,11640806445063,11576349425669,11640806445076,11640806445059,11640806445059,11640806445067,11640806445060,11640806445063,45471633658,274437,274433,335877,45471633441,10477106167811,335876,335873,10477106167899,10477106167824,335878,335873,45471633465,45471633443,45471633449,45471633415,45471633435,45471633419,45471633424,40925986820,274437,274433,335878,335873,11640773939215,11640773939247,11640773939214,40925986838,45471633409,40925986817,204803,204802,274436,274434,274478,274434,274512,274434,274517,274433,10477088342017,274447,274433,274435,274492,274433,274434,274469,274433,274433,88285187,274438,88285190,88285187,88285204,88285186,88285202,397315,397323,88285217,397316,88285214,274445,335878,2682143526420483,335892,335904,397363,397323,397348,397322,397322,397359,11636192972803,397315,11636192972811,397316,274557,335878,2682143526420483,2682143526420491,335875,335914,2682139248230404,397345,397327,397345,397326,397334,397365,397322,397330,274540,335879,2682143778078722,335893,2682143778078722,2682143778078731,335877,2682143778078730,2682143778078757,2682143778078733,2682143778078727,2682143778078763,2682143778078728,2682143778078733,2682143778078727,2682143778078729,2682143778078756,2682143778078735,274443,274435,335875,335903,335914,275048,274434,335876,335906,275061,274433,274666,397325,397348,397350,274473,274436,397320,397361,397381,274498,274435,397321,397355,274499,274434,274457,274433] = 388482476277760 := by decide +kernel
def c3 : K 388482476277760 [67832469,33916235,8479059,2119765,1059883,264971,529944,4239560,8479122,8479123,2119781,1059891,264973,132487,33122,529968] [204803,204802,204802,274434,274434,2682139231453187,274485,274434,2682139231453187,10477088342084,274434,274433,274435,10477105119248,274448,274433,10477088342017,274455,274433,274433,88285187,88285186,274436,686628811804049411,88285186,88285187,88285197,88285186,397338,177606659,397315,397322,177606667,88285209,397316,88285213,397316,177606666,88285219,274446,686628811804049411,335875,10477121896451,335899,2682143526420483,2682143526420494,397324,177606659,397315,177606667,397316,177606663,397350,177606667,397315,397325,177606666,397351,177606663,397315,177606666,397316,2682143778078858,274435,274435,335875,335874,335886,335874,335900,275029,274434,335876,335874,2682143778078734,335877,2682143778078737,2682143778078733,2682143778078727,2682143778078904,2682143778078783,2682143778078728,2682143778078793,2682143778078747,2682143778078728,2682143778078735,2682143778078778,2682143778078741,274451,274433,274722,397324,177606659,397332,177606671,397336,177606671,397347,177606664,274482,274436,397320,397343,177606678,397347,177606666,274482,274435,397321,177606668,397347,177606666,274510,274434,274462,274433,204824,204802,204801,274435,274434,2682139231453187,2682139231453217,10477088342019,274434,274433,10477088342017,10477088342036,274436,274433,274433,88285187,88285185,274437,686628811804049411,88285186,88285187,2682143526420494,686628811804049409,397324,397322,397330,88285211,397315,177606666,397316,88285219,88285204,2682143778078733,274435,274435,335875,335873,686628811804049423,335877,2682143778078737,2682143778078733,2682143778078727,2682143778078904,2682143778078783,2682143778078728,2682143778078793,2682143778078747,2682143778078728,2682143778078735,2682143778078778,2682143778078741,2682143778078735,274437,274433,274731,397324,397348,45436243992,397352,397355,274497,274436,397320,177606678,397346,177606668,397347,177606666,274509,274435,397321,397332,274494,274434,274464,274433,40925986838,204805,204801,204801,274436,274433,88285186,88285185,274437,40925986838,88285189,40925986836,274438,40925986894,40925986836,274434,274436,10477106167882,10477106167821,10477106167815,40925986871,274436,274434,40925986831,344065,204806,344065,344080,397315,10477154402310,397338,10477123993605,10477123993601,45216038913,10477123993606,10477123993613,10477123993607,397317,10477154402342,10477154402312,40925986831,344069,397317,40925986851,397324,40925986821,40925986817,45216038913,87302172,397315,10477154402310,397338,2682143526420485,2682143526420481,45216038913,2682143526420486,2682143526420493,2682143526420487,397317,10477154402342,10477154402312,344083,397315,10477154402309,397335,10477154402310,45418418182,397364,45418418191,10477154402329,10477154402309,10477154402311,344084,397316,397376,45418418200,10477154402347,10477154402316,10477154402320,344093,397317,344127,10477154402314,397329,10477154402310,10477154402316,45418418177,40925986851,87302155,397317,344103,397315,11635941314575,397331,11635941314575,397342,344127,397316,397350,344127,344084,397334,40925986852,204802,344065,204804,87302150,344069,397316,10477154402309,397343,10477154402336,10477154402309,344076,397316,177606666,2682143526420505,2682143526420488,397320,177606678,10477154402342,195530363021422559233,10477154402308,10477154402314,195530363021422559233,344088,397317,177606666,344111,10477154402314,397326,10477154402311,177606662,87302184,87302148,397316,177606666,2682143778078745,2682143778078728,397320,177606678,10477154402342,763790471742947329,10477154402308,10477154402314,763790471742947329,10477088342036,344069,397317,177606666,2682143778078747,2682143778078733,2682143778078727,10477088342027,397324,10477088342027,763790471742947329,177606657,10477088342038,10477088342029,10477088342023,87302152,87302147,397317,177606666,2682143526420526,397317,177606666,2682143526420507,2682143526420493,2682143526420487,344079,344089,397339,177606675,87302168,87302146,10477154402314,2682143526420486,2682143526420506,2682143526420493,2682143526420487,2682143526420491,344069,344103,10477154402320,10477154402312,10477154402316,176619521,40925986827,204804,344065,204802,87302150,344069,397333,87302163,87302148,10477088342026,40925986855,274433,339969,70459398,344065,88354822,397324,40925986832,40925986817,177606657,692248,135169,135169,204806,204801,27164610562,274437,274433,274434,274433,274435,274433,344065,88354822,344074,344096,344094,88354818,274436,344069,344099,344106,88354819,274435,344069,344099,88354821,274433,204804,204801,27164610562,274437,274433,177344513,274435,274433,344065,88354822,344106,45435981825,45435981832,344084,344106,177344513,88354819,274435,344069,177344526,344090,88354821,274433,204805,204801,27164610562,274437,274433,274434,274433,274435,274433,344065,88354822,344118,344123,344099,88354818,274436,344069,344118,344112,88354819,274435,344069,344092,88354821,274433,106041345,204805,106041345,274437,274433,274458,274433,274435,274455,274433,274434,88285200,274438,335879,335876,274538,274435,335875,335876,27182370820,27182370837,274546,274434,335876,27182370819,27182370841,27182370837,106041387,274437,274433,204814,45471633409,274437,274433,45471633440,274435,274433,274434,88285205,274438,335878,335875,335876,11640773939258,274545,274435,335875,335876,11640773939225,11640773939216,274529,274434,335876,11640773939203,11640773939246,11640773939214,45471633463,274437,274433,204815,204802,274437,274433,274472,274433,274435,274464,274433,274434,88285200,274438,335878,335875,335876,274663,274435,335875,335876,274720,274434,335876,274731,397323,397319,397320,274454,274436,397319,397320,274460,274435,397320,274464,274433,204820,204801,274437,274433,274434,274433,274435,274433,274436,274433,88285186,274438,88285194,88285208,88285209,274435,274572,274622,274502,274508,274436,274523,274435,274519,274434,274448,274433,204803,204801,204803,274434,274433,274435,274433,274436,274433,88285186,88285187,274435,88285222,88285204,88285219,274436,274670,274509,274542,274436,274519,274435,274552,274434,274448,274433,204804,204801,204802,274435,274433,274436,274433,88285186,88285186,274436,88285253,88285246,88285208,274437,274530,274594,274436,274595,274435,274530,274434,274451,274433,204805,204801,204801,88285186,88285185,274438,274489,274436,274480,274435,274476,274433,344065,204806,344065,344080,397314,397319,397328,344083,397315,397329,344095,344078,397329,87302159,397314,397319,397328,344083,397314,397319,45418418181,397325,344085,397315,397341,344112,344078,397329,87302159,397315,397329,344095,397314,11635941314565,397324,397341,344112,397315,397333,344115,344084,397333,87302165,344078,397314,397315,344078,397315,344084,397329,87302155,344075,344137,344137,344075,204819,344065,204804,87302150,344069,397315,397326,344082,397315,177606667,397326,344111,344078,397329,87302155,87302148,397315,177606667,397326,344111,397315,177606667,397322,344138,344089,397338,177606661,87302161,87302147,344078,397315,344089,397329,87302153,87302146,344075,344170,344075,204825,344065,204803,87302150,344069,397315,397326,344113,344091,397339,87302168,87302148,344091,397332,87302152,87302147,344085,344078,204842,344065,204802,87302151,344069,204820,344065,204801,87302150,274445,339969,70459398,344065,88354822,397323,692229,135174,135169,135169,204805,204801,27164610562,274437,274433,692225,274435,274433,344065,88354822,344150,177483777,177483790,344090,344092,692225,88354819,274435,344069,344079,88354821,274433,106041346,106041345,204804,106041345,274437,274433,692270,274435,274433,274434,88285200,274438,335878,335875,335876,27182370844,27182370837,11640773939259,11640773939214,692356,274436,274434,335876,27182370819,692243,692250,106041353,274437,274433,204821,204801,274437,274433,274434,274433,274435,274433,274436,274433,88285186,274438,88285229,88285231,88285212,274435,45453877327,45453877283,45453877262,45453877270,274436,274677,274530,274594,274436,274595,274435,274530,274434,274451,274433,692225,204804,204801,204802,274435,274433,274436,274433,88285186,88285186,274436,45453877283,692247,88285189,88285198,274437,692261,692238,274446,177483855,177483786,692332,274435,274435,692240,692244,274457,274434,274452,274433,204805,204801,204801,88285186,88285185,274438,177483809,692273,274435,274435,692238,274456,274433,344065,204806,344065,397330,397313,397322,397313,397320,344095,397314,397313,397324,397313,397325,344112,397315,397313,397320,344115,344084,397333,397313,87302159,397314,397313,397324,397313,397325,177414188,344069,397315,397313,397322,177414169,177414154,344082,177414154,344078,397338,397313,87302164,397315,397313,397320,45452894258,397315,397313,397322,344138,397315,397313,397316,344113,344091,397339,397313,87302159,45452894226,344089,397315,344091,397332,87302155,45452894220,344084,344148,344078,692263,204803,344065,204803,87302150,344069,397316,692237,344074,692235,344073,397335,397313,87302155,87302148,692235,344073,397333,87302152,87302147,344081,344079,692247,204815,344065,204802,87302151,344069,692240,204809,344065,204801,87302150,274449,339969,70459398,344065,88354822,397323,397313,413700] = 390395347337216 := by decide +kernel
def c4 : K 390395347337216 [2119876,2119877,1059939,264985,132493,66247,8281,4141,2071,259,130,1048,16784,67140,268564,268565,134283,33571,8393,4197,2099,525,263,33,17,9,5,3] [135169,413697,204806,413697,274437,274434,274435,274436,6963268358146,274438,274474,106180612,274475,106180611,274473,106180610,413707,274437,204803,413697,204803,177344513,274435,274436,6963268358146,274438,177344564,274436,106180611,177344537,274456,106180610,413707,274437,204804,413697,204802,274435,274436,6963268358146,274438,159842336,274476,106180612,159842317,159842326,45132218369,274455,106180611,45132218388,274457,106180610,413710,274437,204805,413697,204801,274436,6963268358146,274438,274478,106180612,274472,106180611,274469,106180610,413697,274437,27200196610,204805,88215553,88215568,106110991,106111001,88215564,106110980,106110997,88215574,106110980,88215563,106110977,88215632,88215632,763789174612885550,2962312563982337,88215636,88215571,762892037852041260,88215651,11640252928003,159842312,11640252928001,159842338,11635974737921,159842316,194147440185516163073,159842376,88215562,159842327,2962312563982337,88215638,88215581,159842327,88215643,11640252928002,11635974737933,88215593,88215625,88215563,88215608,88215581,88215583,204819,45453807617,106110980,45453807617,26661359628,26661359619,45453807630,22383169551,10472525332509,11571767476225,22383169561,11640252928056,195530065118129225736,45453807617,45453807627,11635974737938,11635974737921,195530065118129225739,195602121612638748673,11635974737954,45453807660,10472525332496,195602121612638748673,45453807617,45453807636,10472525332568,45453807627,45453807625,45453807645,10472525332497,195602121612638748673,45453807617,10472525332491,45453807617,26661359639,26661359618,22383169542,22383169537,11640252928043,45453807618,11635974737926,11635974737921,45453807657,45453807639,45453807626,45453807668,45453807627,26661359652,45453807649,45453807641,763789174612885519,45453807617,45453807635,204820,204802,204802,26661359625,11640252928002,106237955,106237956,11567455731733,159842318,45470781441,11567455731727,26661359641,11640252928002,106237955,106237956,106111029,26661359627,106110980,106110997,11567455731732,11640252928004,106110980,106111008,159842331,11567455731713,26644647945,11640236216340,106111008,106110987,11567455731734,1783700826427402,762892037852041234,106111008,106110991,11567455731748,159842318,11567455731713,11567455731727,106110992,26661359628,26661359619,22383169546,11640252928018,11640252928003,11635974737935,26644647968,11640236216327,1782605576278032,762890942601891841,1783700826427450,1783700826427394,762892037852041219,762892037852041218,26661359745,11640252928030,159842319,11640252928001,159842354,11640236216321,11567455731727,204888,204802,204801,26661359626,11640252928002,106237955,106111000,26661359627,11640252928009,26644647949,11640236216321,106110980,106111011,26661359628,11640252928008,26644647948,11640236216321,413751,204805,204801,413697,274486,70459399,6967597862926,413715,413721,6967597862916,413704,413727,413717,6967597862920,413715,413712,6967597862917,413720,274438,6967597862914,26930712579,45418352641,413700,413728,6967597862916,26930712579,26930712579,11640521297934,413710,40872902668,2962312563982337,413719,6967597862920,26930712579,26930712578,413701,413722,6967597862917,26930712579,413721,274438,6967597862915,26930712578,413700,413717,6967597862921,26930712578,26930712579,413705,6967597862917,26930712578,413723,274438,6967597862916,26930712577,6967597862917,26930712577,413702,274438,6967597862917,6967597862918,413703,70459394,204805,274438,2980047039369218,413713,413717,2980047039369220,11640522280966,50055696672513339097096,11640522280961,11640522280971,413700,50055696672513339097099,50074143136215844978689,413719,2980047039369224,11640522280965,11640522280962,413700,413722,2980047039369221,11640522280967,413717,274438,2980047039369219,11640522280962,413700,413728,2980047039369230,11640522280962,11640522280963,413710,2980047039369221,11640522280962,40855076879,11640522280961,413711,274438,2980047039369220,11640522280961,2980047039369221,11640522280961,413702,274438,2980047039369221,2980047039369222,413703,70459395,204804,274438,106237955,159842329,2962381518340097,413717,177541121,177541140,413703,413707,106237961,413746,177541121,177541130,413713,413711,106237957,159842337,177541121,2962381518340111,413712,274438,106237956,413715,177541121,413709,106237961,413741,274438,106237957,6967614836746,2980047056343041,106180612,758388442451607563,106180623,413716,70459396,204803,274438,106237957,413713,274438,106237957,6967614836746,2980047056343041,106180612,106180626,413703,70459397,204802,274438,274471,106110977,413697,692225,135173,413697,135170,204804,413697,204802,274435,274436,6963268358146,22601207810,274436,106180611,274468,106180610,413711,274437,204805,413697,204801,274436,6963268358146,22601207810,274436,106180611,274466,106180610,413697,274437,27200196610,88215554,204803,88215553,106110979,1783705087774726,88215557,106110980,88215574,106110980,88215569,106110977,1783705087774727,88215557,26661359619,22383169546,88215573,88215567,1782601264533516,1783705087774739,88215557,88215578,204836,204802,204801,1783705087774727,26661359619,105189384,106110986,1783705087774727,26661359620,26914131985,106110985,1783705087774728,26661359620,26914131983,413721,204805,204801,413697,1783705087774728,274467,26930712580,70459395,204804,274438,6967597862915,26930712578,413700,6967597862921,26930712578,26930712579,413705,6967597862917,26930712578,413718,274438,6967597862916,26930712577,6967597862917,26930712577,413706,274438,6967597862917,6967597862918,413714,70459396,204803,274438,106237957,331778,413705,274438,106237957,105189384,6967614836738,106180612,413707,70459397,204802,274438,105189384,274462,106110977,413697,135174,413697,135169,204805,413697,204801,6963268358146,22601207809,413697,274437,27200196610,88215553,204804,88215553,106110978,1783705087774727,413709,204805,204801,413697,1783705087774727,274443,26930712579,70459396,204803,274438,6967597862917,6967597862918,413703,70459397,204802,274438,105189383,274443,106110977,413697,344065,409601,135174,344065,409601,204805,344065,409601,22618968083,413697,204806,413697,70389765,27200266242,70389766,413709,344065,409601,274433,339969,405505,204801,270337,335873,622593,688129,483328,65537,483329,135175,483329,204806,2082832093741058,344065,88354822,344074,622603,88354818,274436,344069,344079,159657985,622593,204804,2082832093741058,344065,88354822,344089,344079,88354826,274436,344069,344079,88354832,274435,344069,622601,8136044969986,204805,204802,274437,274433,274434,274433,622593,88285187,274438,31763669002,622603,274435,622657,274438,622609,274445,274436,159658010,622604,274437,274433,204803,204802,123936771,274434,274433,274435,274433,88285187,31763668995,274435,31763669019,31763669007,274449,10477124132898,10477124132889,10477124132877,274438,274489,274436,274480,274435,274476,274433,622593,483329,204805,204801,88285186,274438,622613,274434,274436,622613,344065,204806,344065,344080,8067073835024,159727623,483341,622593,344069,483335,2083945027076107,87302156,40889491480,483341,344069,483363,483347,344069,483343,483342,483349,344069,483335,622610,87302155,344075,159727632,622599,344069,483342,204802,344065,204804,87302150,344069,2981146515341336,483331,45216038914,483341,344069,2981146515341316,40889491457,2981146515341327,483338,344069,483335,763192282052689931,87302152,87302148,40890474513,483331,45484474369,40890474504,483358,159588353,344069,483338,159588377,87302156,87302147,40889491466,344078,483344,622593,204804,344065,204802,87302151,483341,274433,339969,70459398,344065,88354822,135187,483329,135170,177274881,204805,2082832093741058,344065,88354822,159518742,344069,45435912193,159518734,177274881,159518721,8136044969986,204805,204802,274437,274433,274434,274433,274435,274433,88285187,274438,31763669017,31763669007,274443,2981210940833823,2981210940833804,274449,274530,274489,274436,274480,274435,274476,274433,177274881,204804,204802,123936770,274435,274433,88285187,31763668994,274436,177274917,31763668997,274446,45435912225,177274929,274435,274435,177274894,274456,274433,483329,204805,204801,88285186,274438,177274913,274435,274435,344078,204806,344065,8067073835012,87302155,11654512640008,483351,195529767094660169730,483341,45418086401,344069,50055768730107393605634,8067073835013,483338,344069,483335,2083945027076107,87302156,483343,45484474369,483337,483349,11635940982788,2682079352586245,11635940982785,483331,2682079352586241,2682079352586256,483340,344069,50055768730107393605634,2682079352586246,2682079352586249,483329,344069,483338,686631088387391499,87302159,11635940982793,344075,50055768730107393605634,344078,483344,177274881,204803,344065,204803,763790416378200066,87302151,87302148,344079,177274896,483333,204804,344065,204802,87302151,483341,274433,339969,70459398,344065,88354822,622610,31781355520,135172,105971713,204806,204801,123867137,274436,22601207811,274438,622613,105971713,274447,31745773571,10477106237477,105971713,622604,123867137,274437,27182301186,105971713,123867137,204803,204801,11645050028033,274436,22601207811,274438,105971776,274447,105971783,274448,105971804,274452,274478,27182301188,274472,27182301187,274469,27182301186,105971713,274437,622593,204805,204801,204801,22601207811,274438,622613,274435,27182301188,622613,105971713,274437,88215555,204804,88215553,105971713,622614,88215563,105971722,40890404865,622599,88215557,105971713,204802,2980042708746242,31763664900,763191178246094849,331786,331802,331808,10477088608260,331802,195602421779363135510,105971742,105971742,105971743,105971749,105971727,763790278436061186,105971743,622593,204805,31763599361,31763599376,27164475407,27164475408,622599,31763599365,31763599372,27164475398,31763599426,31763599433,31763599375,31763599374,31763599395,31763599372,622615,622613,622635,622607,31763599374,204802,204802,2981142220374017,331787,331779,331780,27164475418,27164475431,763789170368118798,27164475400,27164475430,11644781592586,2962308319215618,27164475400,11644781592609,12814277952635031717675010,27164475400,11644781592580,11644781592579,11644781592578,27164475400,763790278436061186,27164475406,27164475430,11644781592601,11644781592578,11644781592579,27164475398,7929131696144,10472524939286,10472524939285,10472524939273,10472524939276,10472524939265,10472524939273,49721421212296464957487,2981008573202449,50016569118588163915781,764071753412771841,764071753412771842,12819000319117901362888739,12819000319117901362888706,2962308319215633,10472524939309,10472524939287,10472524939280,10472524939273,10472524939323,763790278436061322,49721421213408811090061,622634,204804,204802,204801,27164475394,622613,622611,105971725,204805,204801,204801,622618,274443,70459399,331791,105971717,105971715,105971731,105971728,622593,331781,622603,331782,622602,622600,105971718,274438,331779,105971716,105971714,105971715,105971743,105971738,331780,105971716,105971714,159657985,159657999,105971720,10472542765077,159657989,105971716,331781,105971731,331786,124063775,105971729,622593,274438,331782,622602,105971713,274438,331782,622601,7998119477259,622602,27182301188,105971719,70459394,204805,274438,331779,105971716,105971714,105971715,105971742,45215973389,105971720,331780,105971716,105971714,105971715,124063768,2963627679547394,105971720,45484408847,2963627679547394,105971720,45215973393,105971726,331781,105971731,331791,124063780,105971734,274438,159588353,331781,159588364,105971716,159588364,331782,195300644264627798025,159588353,195300644264627798023,159588362,124063748,159588365,105971721,274438,331782,105971729,274438,331782,2981077560983586,27182301189,27182301202,105971719,622593,70459396,204803,274438,331782,622612,105971719,70459397,204802,274438,622608,274443,27164475393,105971713,135172,45471563777,123867139,45471563777,204804,204801,40926056449,274436,22601207811,22601207810,45471563777,274437,10477106237443,10477106237466,10477106237441,45471563777,40926056464,274437,11640773869570,45471563777,40926056449,204805,204801,204801,22601207811,8131499462659,274435,11640773869581,274448,11640773869571,45471563790,274437,88215555,88215554,45471563777,204803,40890404865,45471563777,533472270641004558,7929131696131,763789312554827790,763789312554827785,45471563786,40890404870,45471563789,40890404865,40890404865,40890404879,45471563777,31763599363,204802,31763599361,533472270641004559,763788083691126792,2681941410447366,195376942730798235649,12814278024410059823710222,11640756043795,31763599365,50055773516281509314562,11640756043780,31763599380,31763599372,11640756043782,11640756043777,533472270641004556,7929131696132,50016569118588163915791,11576384094210,2681941410447369,2978813828268041,2962459095924738,2681941410447364,11576384094209,2681941410447361,136573705123716661264,31763599391,195377206549198143489,5734386761736,2962459095924740,764071753412771841,11576384094210,50016569680434344230927,11576384094210,31763599376,50055773516281509314562,11576384094223,11576384094210,31763599383,31763599375,11576384094227,533472270641004561,2681941410447371,195377206549198143517,764071753412771848,763790278436061211,2963416387158026,50055773516281509314562,31763599406,204803,10477124063233,11640756043779,10477124063233,533472270641004557,7929131696131,2681941410447374,2681941410447369,2981008573202449,195377206549198143498,764071753412771854,764071753412771842,763790278436061203,763790278436061188,763790278436061185,2963416387158029,2963416387158018,50055773516281509314562,10477124063292,204804,204802,204801,11640756043778,533472270641004558,195377206549198143507,50055773516281509314587,45471563789,204805,204801,204801,45471563794,274456,70459399,331790,331778,11640805326850,11640805326851,124063747,763790489728450568,2981215553519624,331799,331778,11640805326850,11640805326851,124063747,763790489728450568,11654512574474,2981215553519617,11654512574478,331792,331778,11640805326850,159715330,124063747,2682152702836744,2981215553519617,124063747,763790489728450562,40926253062,2981215553519625,331785,124063747,2981215553519630,331786,331778,456909986070659083,159715331,124063747,124063745,40926253058,7998119477262,11640805326850,11640805326855,11640805326853,11640805326856,274449,11640756043777,331780,331778,11640756043778,11640756043779,124063747,11640756043789,124063747,11576348639234,11640756043784,10477106434052,11640756043777,10477106434049,11640756043790,331781,124063747,11640756043786,331791,331778,195602385439661686789,456909986070659077,763154760731918337,124063756,124063745,11654512574473,11640756043782,274438,331780,331778,11640805326850,159715330,124063747,123076615,45484408833,2682152702836738,2981215553519617,11576331862018,40926253068,2981215553519626,11576331862018,331781,124063747,2981215553519623,40926253067,331782,331778,456909986070659076,2981073215946753,195530327845623758850,159715330,124063747,124063745,40926253058,7998119477265,11640805326850,7998119477249,195530328932233707531,11640805326852,123076616,2981215553519617,11576331862018,274442,331782,124063747,7998119477267,11640805326850,11640805326851,274447,331782,331778,7998119477267,7998119477250,2682010398228484,274456,11640805326859,45471563781,70459395,204804,274438,331780,331778,45471563778,159715330,124063747,123076615,45471563777,11658807541762,45471563777,764071960393089026,40926253064,45471563780,331781,124063747,45471563789,764071960393089026,40926253058,331782,331778,194147722760020951053,50055696953996938969090,159715330,124063747,124063745,40926253058,45471563786,274438,331782,124063747,40926253064,45471563777,274438,331782,331778,159715336,763790347423842314,2963485374939138,763790347423842310,11640773869572,45471563787,70459396,204803,274438,331782,11640773869593,45471563787,70459397,204802,274438,274466,11640756043777,45471563777,622593,483329,135174,135169,483329,204805,204801,22601207810,274438,274434,622593,88215554,483329,204804,88215553,533472270641004557,195377206549198143491,622593,533472270641004565,195377206549198143491,194224285044591296516,622605,204806,204801,2083945027076098,622621,483340,204802,204801,763192282052689922,2981146515341351,763790278436061186,483340,622593,204804,204801,204802,622618,483329,274433,70459399,331789,483329,331783,483329,622598,331780,124063745,483329,7998119477255,483335,274438,331778,483329,331784,483329,331788,124063745,483329,7998119477255,483337,622593,274438,331781,7998119477255,483335,274438,2083876072718347,70459395,204805,274438,331778,483329,331784,483329,331788,124063745,483329,2981077560983559,483337,274438,159588353,331780,124063745,483329,2981077560983559,159588363,483329,274438,331781,2981077560983559,483335,274438,763192213098332171,622594,70459396,204803,274438,622608,274438,483342,70459398,204801,274438,344065,135175,344065,8140410126337,483329,22618968066,8140410126338,204805,204802,88346628,88346629,31511871490,87298059,195372702949570773001,195377225314195472388,622599,31763668997,31763669004,31511871504,31511871490,483329,344065,8140410126337,135171,344065,2981219851632641,483329,22618968066,2981219851632642,204805,204802,88346628,88346629,11645103439874,87298057,87298050,40889487369,31763669007,31763669004,11645103439888,11645103439874,483329,344065,2981219851632641,622593,135173,344065,135170,204804,344065,204802,204823,344065,204801,123867137,22618968066,70389762,204805,204802,70389765,88285187,70389766,31761567750,70389779,204806,204801,31745773573,88285186,31745773575,87298052,31745773586,344065,204806,344065,124125201,483331,274433,339969,135174,274433,339969,22349549575,274438,344065,204801,270337,335873,692225,622593,413697,479233,65543,413697,479233,135174,413697,479233,204805,1782596699881474,6963250462722,483329,204804,204802,31781494786,413697,479233,274433,2065180029747203,70459396,204803,274438,413709,483329,413697,27200126978,483329,135173,88145921,31781425154,204804,204801,106041345,483346,70389763,483329,204806,2082836658196482,88145921,70389766,8136080625678,204805,204802,27182370822,22601072643,27182370822,27182370835,483340,88145921,204806,204801,2083807084937233,413698,479233,274433,8067109421059,135172,274433,6967597793281,413697,483329,413697,204801,270337,52563975,274433,70459399,2066283887656973,483329,124145668,344066,409601,475137,274433,339969,405505,204801,270337,335873,135169,200705,266241] = 36028797018963968 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 11760 [] c :=
  Cov.closed (cv w c0 (cv w c1 (cv w c2 (cv w c3 (ce w c4)))))
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((11760 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G44433333333

namespace G633333333
def cls : Cls := mkCls 9 [3,3,3,3,3,3,3,3,6]
def K := ckG cls 1728 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] [344091,88354820,204815,274437,274433,274439,274446,274452,274433,483329,204803,204801,88285186,274436,344073,204804,344065,483349,344067,483333,2083945027076103,87302152,344071,483335,204802,344065,204802,87302149,483332,274433,339969,70459396,344065,88354820,135177,105971713,204804,204801,123867137,274434,105971729,123867144,274435,27182301186,105971713,123867137,204803,204801,204801,274439,105971721,274435,204805,88215553,105971713,88215572,105971713,204803,31763599361,27164475409,31763599369,31763599368,27164475396,31763599390,204802,204802,204801,27164475394,105971727,204803,204801,204801,274443,70459397,105971733,124063764,105971716,274436,105971721,274436,7998119477262,105971717,70459394,204803,274436,105971718,70459395,204802,274436,274439,27164475393,105971713,483329,135172,135169,483329,204803,204801,22601207810,274436,88215554,483329,204802,88215553,533472270641004553,204807,204801,2083945027076098,483339,204802,204801,204802,483331,274433,70459397,331785,483329,331781,124063745,483329,7998119477253,483330,274436,483334,274436,70459397,204803,483334,70459396,204801,344068,135173,344065,8140410126337,483329,22618968066,8140410126338,204803,204802,88346626,88346627,31511871490,87298055,31511871497,483329,344065,8140410126337,135171,344065,135170,204802,344065,204802,204805,344065,204801,123867137,22618968066,70389762,204803,204802,88285189,204809,204801,88285188,344070,204804,344065,483332,274433,339969,135172,274433,339969,22349549573,344068,204801,270337,335873,413697,479233,65541,413697,479233,135172,413697,479233,6963250462723,483329,413698,479233,274433,2065180029747203,483330,413697,27200126978,483329,135171,88145921,31781425154,483330,70389763,483329,8136080625667,483330,88145921,413700,479233,274433,8067109421059,135170,274433,6967597793281,413697,483329,413697,204801,270337,52563973,274433,344069,409601,475137,274433,339969,405505,204801,270337,335873,135169,200705,266241] = 68719476736 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 1728 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1728 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G633333333

namespace G5443333333
def cls : Cls := mkCls 10 [3,3,3,3,3,3,3,4,4,5]
def K := ckG cls 6552 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [128,258,518,16608,66436,132874,1063000,1063001,531501,265751,33219,8305,4153,2077,1039,260,522,16736,33474,66950,66951,66952,133906] [413718,106250244,274440,344069,344065,344071,344071,344079,344065,552961,274435,274433,106180610,344068,413707,274436,413697,413706,552967,105197586,413705,552971,274434,413697,274434,105197573,552969,344065,409601,88354820,413697,106250244,204817,274437,344069,344071,344082,344067,274436,274433,141762561,344066,141762582,344067,344078,344066,141762561,274435,274433,274433,344071,344078,344067,274437,106110977,106110986,106111007,274445,36344897537,36344897546,36344897546,36344897586,274434,274434,274433,274492,274433,274505,274433,274434,274455,274433,274433,344084,88354821,344108,344091,344099,88354828,274435,344068,344086,88354826,274434,344068,344081,88354831,274433,344068,552961,204804,204801,552961,274435,274433,27182505986,344068,106110978,552961,274434,106110977,274458,274433,552984,552980,274434,274433,274434,552972,344065,88354821,401417,552961,401415,141959169,552961,552977,344068,401411,552975,344068,88354829,274435,344068,344076,552967,88354820,274433,344068,413697,204805,413697,274436,413697,552985,274434,413697,274434,552984,27200266242,274437,88285188,88285186,552961,106180619,552970,88285196,36327071771,552971,88285188,274435,274434,106242050,106242051,106180611,105193479,106180617,105193490,36344967177,36344967176,553004,413697,274436,413697,204817,413697,204802,274434,413697,274434,274444,413697,274433,141762561,27200266242,88285186,274435,274434,88285187,106180611,88285188,36342865924,88285194,274436,274433,36327071747,106180610,36327071749,105193474,36327071754,413697,274436,413697,552971,344065,409601,204804,344065,409601,26930847749,344068,413697,274433,339969,405505,135169,204806,274437,344071,274438,344077,344077,344065,274435,344071,274446,274494,274434,9304310747145,9304310747146,274554,274434,274433,274476,274433,274434,274433,274435,274433,344065,88354821,344099,344084,344099,88354818,274435,344068,344088,88354819,274434,344068,344091,88354820,274433,204805,204801,141692929,274435,141692945,344067,274437,27181387778,27181387785,36309176327,141693044,274434,274434,274433,141692972,141692948,274436,274433,274434,274433,141692929,344065,88354821,141692950,344076,36327002139,141692939,344068,88354818,274435,344068,344088,36309176321,344079,141692929,88354820,274433,204804,204801,204801,274435,344071,274437,27181387778,27181387777,274475,274434,9304310747137,274524,274434,274433,274468,274433,274434,274433,274435,274433,344065,88354821,344130,344088,344091,88354818,274435,344068,344081,88354819,274434,344068,344074,88354820,274433,204806,106041345,274436,274433,274461,274433,274434,274445,274433,274433,88285211,106041352,88285194,88285196,88285185,106041354,88285188,274441,106041354,106041350,106041353,106041351,106041359,9304059088941,9304059088937,106041386,106041366,106041353,274452,274433,106041409,106041364,274448,27182370884,274550,274434,27182370833,274486,274433,27182370846,27182370844,27182370823,106041385,274436,274433,204812,36344827905,274436,274433,36344827929,274434,274433,274434,36344827928,88285187,36344827905,274436,274433,335875,335887,335921,335902,36344827921,36344827933,36344827912,274451,335877,335886,335894,9304311730201,9304311730189,9304311730183,274590,274434,335875,335885,9304311730194,9304311730239,9304311730184,274479,274433,335876,9304311730179,9304311730203,9304311730184,9304311730191,36344827934,274436,274433,204817,204802,204801,274434,274434,274433,274465,274433,274471,274433,274434,274444,274433,274433,88285196,88285185,274436,274433,88285188,88285204,88285185,88285222,88285196,274443,335877,335873,335883,335873,335876,335873,274627,274434,335876,335873,274520,274433,335876,274580,141955124,274460,274435,274460,274434,274465,274433,204815,204801,274436,274433,274434,274433,274435,274433,88285186,274437,88285205,88285199,274444,274496,274522,274489,274435,274474,274434,274472,274433,204803,204801,204802,274434,274433,274435,274433,88285186,88285186,274435,88285203,274441,274504,274488,274435,274455,274434,274463,274433,204804,204801,204801,274435,274433,88285186,88285185,274436,88285218,88285197,274437,274515,274435,274473,274434,274457,274433,344065,204805,344065,344108,344101,141955084,344092,87302175,344101,344085,344105,87302174,141955084,344092,141955077,141955083,344090,344096,141955099,87302159,344072,344095,344096,204817,344065,204803,87302149,344068,344085,87302166,87302147,344085,344089,87302177,87302146,344072,344087,204814,344065,204802,87302149,344068,344076,141955096,87302151,87302147,344074,204822,344065,204801,87302149,274442,339969,70459397,344065,88354821,552977,135173,135169,552961,204804,204801,552961,274435,6958721798146,27164610562,552961,274434,274434,274448,274433,274434,274433,552961,344065,88354821,552982,552973,344079,552974,344068,88354818,274435,344068,344071,552961,88354820,274433,106041346,552961,204803,106041345,274436,274433,552984,274434,274433,274434,552967,88285187,552961,274436,88285188,106041353,88285188,274440,335877,552961,335881,141893633,552961,552982,27182370819,552965,553001,552980,274435,274434,335876,27182370819,552987,106041345,274436,274433,204812,204801,274436,274433,274434,274433,552961,88285186,274437,552982,88285188,552976,274435,553028,274437,552979,552982,274448,274435,141832219,552971,274436,274433,204803,204801,204802,274434,274433,274435,274433,88285186,88285186,274435,88285205,274438,36327071773,36327071751,274438,274496,274435,274448,274434,274449,274433,552961,344065,204805,344065,397326,552961,397320,141955073,552966,552974,344068,397314,141955073,397315,141901825,552983,344068,397331,552961,87302159,397314,141955073,397315,36326088705,344090,397315,141955073,344077,397315,344082,397327,141955073,552962,87302153,344078,141901843,552967,344068,552977,204802,344065,204803,87302149,344068,344073,87302161,87302147,141762566,344068,87302162,87302146,36326088710,344071,552969,204804,344065,204801,87302149,274441,339969,70459397,344065,88354821,413705,135174,413697,204805,413697,274436,274434,552961,6963268358146,274437,552976,274435,106180611,552980,413697,274436,204803,413697,204802,274434,274435,6963268358146,274437,274463,106180611,274451,106180610,413706,274436,552961,27200196610,204804,88215553,552980,88215560,106110987,36327002113,552965,88215556,106110977,88215601,88215583,88215584,552976,552976,88215556,552972,204811,204802,204802,26661359623,106237954,106237955,26661359640,106237954,141762561,141762580,106110979,26661359625,106110984,106110999,9303774007310,106110988,106110981,106111000,26661359626,26661359618,36344897547,36344897543,26644647952,1782605576278027,36344897558,36344897560,26661359627,553016,413697,204804,204801,413697,552980,274433,70459398,6967597862923,552970,6967597862914,413715,552967,6967597862916,552967,413697,274437,6967597862914,26930712578,413704,6967597862922,26930712578,26930712578,141832200,6967597862916,26930712578,413708,552961,274437,6967597862916,6967597862917,413701,70459394,204804,274437,106237954,413706,106237957,413718,413701,106237958,413708,274437,141762561,106237956,141762575,413697,274437,106237956,6967614836744,106180615,413703,552961,70459396,204802,274437,552972,274437,106110977,413697,135172,413697,135170,204803,413697,204802,274434,274435,6963268358146,22601207810,274435,106180611,274442,106180610,413703,274436,204804,413697,204801,141692929,6963268358146,22601207810,274435,106180611,141692940,413697,274436,27200196610,88215554,204802,88215553,106110979,1783705087774725,88215556,88215561,106110977,1783705087774726,88215556,88215561,88215561,1783705087774735,88215556,88215558,204813,36327002113,106110978,36327002113,1783705087774727,26661359619,36327002119,36327002114,413705,204804,204801,413697,1783705087774727,274444,26930712580,70459394,204804,274437,6967597862915,26930712578,6967597862918,26930712578,413699,274437,6967597862915,26930712577,6967597862918,26930712577,413699,274437,6967597862916,6967597862917,413700,70459395,204803,274437,2381912713859075,9304060071938,2381912713859077,9304060071938,9304060071938,413697,274437,2381912713859076,2381912713859077,413700,70459396,204802,274437,105189383,274440,106110977,413697,552961,344065,409601,135173,344065,409601,204804,344065,409601,22618968078,413697,204805,413697,70389764,27200266242,70389765,413705,344065,409601,274433,339969,405505,204801,270337,335873,65536,135174,204806,274437,274450,274434,274473,274434,274433,344065,88354821,344083,88354827,274435,344068,88354825,274434,344068,204815,274437,274488,274434,274485,274434,274433,344084,88354821,344085,344079,88354827,274435,344068,344074,88354829,274434,344068,204810,274437,274457,274434,274484,274434,274433,344065,88354821,344088,344074,88354828,274435,344068,88354824,274434,344068,204811,274437,27163492353,274447,274434,9304309694466,274476,274434,274433,274454,274433,274434,274433,274435,274433,88285197,88285199,88285187,88285201,88285204,274437,274690,274433,274541,274468,274458,274497,274461,274435,274450,274434,274466,274433,204804,204802,274435,9304292851713,9304292851737,274434,274434,274433,274489,274433,274434,274433,274435,274433,88285187,274437,88285188,88285216,88285185,88285224,88285186,88285187,88285231,88285230,88285209,274436,274433,335875,335903,335893,335885,274638,274497,274496,274522,274489,274435,274474,274434,274472,274433,204803,204802,204801,274434,274434,274433,274456,274433,274434,274433,274435,274433,88285187,88285185,274436,274433,88285188,88285187,88285226,88285201,274437,274495,274466,274504,274488,274435,274455,274434,274463,274433,204805,204801,88285186,274437,274450,274435,274445,274434,204816,204801,88285186,274437,274450,274435,274442,274434,204813,204801,88285186,274437,274462,274435,274450,274434,344074,204805,344065,344100,344090,344102,344090,87302159,344090,344095,344096,87302168,344074,204817,344065,204803,87302149,344068,344080,87302156,87302147,344080,344087,87302162,87302146,344068,204814,344065,204802,87302149,344068,344081,87302168,87302147,204813,344065,204801,274433,339969,70459397,344065,88354821,135179,135169,141623297,204804,274437,1781428485554178,36309106711,141623316,274434,274434,274433,344075,88354821,141623318,344068,141623312,88354818,274435,344068,344073,36309106689,141623297,204806,27163492354,274435,27163492353,36291280921,274434,274434,274433,274489,274433,274434,274433,274435,274433,88285212,88285217,88285185,88285204,88285186,88285187,88285219,88285204,88285219,274437,9299730432007,9299730432031,9299730432001,9299730432040,9299730432002,9299730432003,9299730432047,9299730432027,9299730432015,9299730432015,9299730432001,9299730432014,274436,274433,36324835415,274629,274497,274496,274522,274489,274435,274474,274434,274472,274433,141623297,204803,204802,204801,274434,274434,274433,141623330,274436,274433,274434,274433,141623297,88285187,88285185,274436,274433,88285187,88285196,88285186,141623297,141623318,141623309,88285199,141623310,88285188,274437,141623318,141623324,274435,141623364,274437,141623315,141623318,274448,274435,36309106715,141623307,274436,274433,204805,204801,88285186,274437,141623312,274434,274435,141623316,204803,204801,88285186,274437,274462,274435,274450,274434,141623306,344065,204805,344065,141623316,344072,36326932501,141623301,344068,87302163,9299478773781,344072,344095,344096,141623312,87302153,344068,141623308,204811,344065,204803,87302149,344068,344080,9299478773772,344074,87302161,87302147,9299730432012,36291280903,344068,36291280913,87302151,87302146,9299478773763,141623306,204804,344065,204801,274433,339969,70459397,344065,88354821,135183,135169,135169,204804,274437,1781428485554178,1781428485554177,274435,274434,609767378180571137,274444,274434,274433,344065,88354821,344098,344073,88354823,274435,344068,88354821,274434,344068,204806,27163492354,27163492353,274434,27163492353,274456,274433,274434,274433,274435,274433,88285197,88285215,88285187,88285216,88285208,274437,274783,274433,274548,274495,274466,274504,274488,274435,274455,274434,274463,274433,204804,204802,9304292851713,274434,9304292851713,9304292851736,274436,274433,274434,274433,274435,274433,88285187,274437,88285188,88285202,88285204,88285186,88285187,88285249,88285223,88285195,274436,274433,335875,335885,335890,335883,274580,274520,274503,274503,274515,274435,274473,274434,274457,274433,204803,204802,204801,274434,274434,274433,274452,274433,274434,274433,274435,274433,88285187,88285185,274436,274433,88285188,88285187,88285220,88285191,274437,274502,274464,274482,274496,274435,274448,274434,274449,274433,204805,204801,88285186,274437,274462,274435,274450,274434,204812,204801,88285186,274437,274458,274435,274441,274434,204810,204801,88285186,274437,274466,274435,274446,274434,344071,204805,344065,344116,344095,344096,87302168,344095,344080,344087,87302164,344096,344094,344081,87302171,344068,344075,204816,344065,204803,87302149,344068,344073,87302158,87302147,344073,344073,87302159,87302146,344068,204813,344065,204802,87302149,344068,344071,87302158,87302147,204812,344065,204801,274433,339969,70459397,344065,88354821] = 761014517760 := by decide +kernel
def c1 : K 761014517760 [535628,535629,267815,66954,267820,267821,133911,16739,4185,2093,1047,262] [135169,105971713,204805,204801,274436,274434,274435,105971745,105971735,105971755,274442,105971721,105971724,105971743,105971721,105971790,274444,274433,105971730,105971783,274445,274451,27182301187,274446,27182301186,105971726,274436,204803,204801,204802,274434,274435,105971734,105971744,274442,105971733,105971721,105971746,105971783,274444,274433,105971742,274445,274451,27182301187,274443,27182301186,105971722,274436,204804,204801,204801,274435,105971733,105971743,105971721,105971746,105971783,274445,105971733,105971726,105971749,105971719,105971808,274450,274433,105971731,105971785,274447,274463,27182301187,274451,27182301186,105971722,274436,204806,88215553,105971713,88215586,105971715,88215567,105971713,204803,2381908383236098,9304057970740,9304057970745,9304057970695,9304057971042,9304057970750,9304057970752,9304057970740,105971791,105971740,105971742,105971748,105971724,105971745,204802,204803,204801,105971724,105971734,105971724,105971729,105971744,105972268,105971739,105971735,105971743,105971717,105971736,204804,204802,27164475646,27164475411,205113,204802,204802,27164475502,27164475420,27164475407,204982,204802,204801,27164475501,27164475422,27164475404,27164475429,27164475397,27164475425,27164475398,27164475422,105971781,204804,204801,204801,274453,70459398,105971729,105971735,105971736,105971722,105971713,105971736,105971743,274437,105971741,105971726,105971713,105971730,105971743,274437,105971737,36340826114,105971719,105971713,105971737,105971724,105971780,274437,105971739,70459394,204804,274437,105971720,105971728,105971730,274437,105971729,9290653171714,105971717,105971713,105971734,105971717,105971762,274437,105971735,70459395,204803,274437,105971737,105971714,105971734,105971718,105971785,274437,27182301227,105971719,70459396,204802,274437,274446,27164475393,105971713,135172,36344758273,204805,204801,274436,274434,36344758273,22601207811,36344758273,274436,274433,36344758299,36344758280,36344758371,274451,274458,9304311660547,274455,9304311660547,9304311660557,36344758273,274436,204803,204801,204802,274434,274435,22601207811,609769645906395137,274436,274433,274594,274463,274460,274469,274434,274435,274436,36344758273,88215555,36344758273,204802,204803,204801,331784,36344758309,36344758280,331782,36344758298,331781,36344758311,331786,331838,331838,331828,331871,331837,331805,331819,331849,331826,331818,331792,36344758332,36344758303,36344758285,36344758279,36344758330,36344758296,204804,204802,331786,331787,331795,331811,331794,331794,331823,331791,331798,9304293834855,9304293834767,205246,204802,204802,331784,331793,331786,331815,331797,331794,9304293834789,9304293834921,9304293834765,9304293834759,9304293834810,9304293834776,204871,204802,204801,331785,331788,331790,9304293834773,9304293834781,9304293834765,9304293834759,9304293834810,9304293834776,9304293834753,36344758346,204804,204801,204801,36344758292,274433,70459398,331788,36344758277,36344758273,331802,9304343117830,9304343117836,36344758312,331781,36344758308,274437,331779,9304343117831,9304343117833,331813,9304311660555,9304311660552,9304311660545,9304311660569,9304311660557,9304311660551,331781,9304343117884,9304343117832,9304343117836,36344758289,274437,331781,36344758317,70459394,204804,274437,331779,9304343117829,331795,9304343117834,9304343117831,331820,9304343117870,9304343117829,9304343117831,274444,9304293834753,331781,9304293834802,274437,331781,274485,9304343117834,36344758274,70459396,204802,274437,274452,9304293834753,36344758273,135170,135170,135169,204803,204802,204801,274434,274436,274434,274435,22601207811,22601207809,274436,274433,274509,274563,274434,274474,274433,274484,274434,274435,274436,204805,204801,274436,274434,274435,22601207811,22601207809,274436,274433,274594,274463,274460,274469,274434,274435,274436,204803,204801,204802,274434,274435,22601207811,22601207809,274436,274433,274491,274459,274451,274459,274434,274435,274436,204804,204801,204801,274435,22601207811,22601207809,274436,274433,274531,274467,274458,274459,274434,274435,274436,88215555,88215553,204802,88215553,141951025,88215578,88215573,88215577,88215617,88215561,141951007,141950984,88215577,88215561,88215559,88215621,88215561,88215561,204812,204802,331786,331777,331787,331777,331785,331777,331813,331777,331784,331777,331780,331777,331805,331777,331788,331777,331784,331777,205432,204802,204802,331784,331777,331780,331777,331796,331777,331783,331777,331780,331777,205182,204802,204801,331785,331777,331783,331777,331781,205309,204801,141951028,141951072,141950993,141950993,204871,204801,204803,204904,204801,204802,141950997,204863,204801,204801,274457,70459398,331788,331777,331830,331777,331822,331777,141950986,331838,331777,141951047,274453,331779,331777,331795,331777,331827,331777,274497,331780,331777,331825,331777,141951024,141950989,141950989,274451,331781,331777,274476,70459410,204804,274437,331780,331777,331792,331777,274460,331780,331777,331799,331777,274473,331781,331777,274455,70459403,204803,274437,331780,331790,331777,141951004,274444,331781,331777,274462,70459404,204802,274437,274449,70459405,204801,274437,135174,135169,204805,204801,22601207810,274437,274434,274435,204803,204801,22601207810,274437,274434,274435,204804,204801,22601207810,274437,274434,274435,88215554,204804,88215553,88215576,88215583,88215589,88215567,204815,204802,204951,204802,205009,204801,204925,204801,204803,204898,204801,204802,204884,204801,204801,274433,70459398,331787,331782,331783,331790,274448,331778,331783,331795,274453,331779,331797,274469,274446,70459400,204804,274437,331778,331783,331791,274449,331779,331799,274472,274446,70459401,204803,274437,331779,331793,274475,274452,70459406,204802,274437,70459403,204801,274437,135172,135169,135170,204803,204801,22601207810,274437,274434,274435,204804,204801,22601207810,274437,274434,274435,88215554,88215554,204802,88215553,88215576,88215578,88215583,88215558,204813,204802,204978,204801,204929,204801,204803,204873,204801,204802,204867,204801,204801,274433,70459398,331787,331782,331783,331778,331791,274453,331778,331783,331778,331787,274449,331779,331778,331789,274472,274446,70459400,204804,274437,331779,331778,331782,274446,331779,331778,331783,274454,274445,70459401,204803,274437,331779,331778,331783,274461,274449,70459404,204802,274437,70459403,204801,274437,135173,135169,135169,204804,204801,22601207810,274437,274434,274435,88215554,88215553,204803,88215553,88215583,88215565,88215596,88215559,88215587,88215559,204813,204801,204980,204801,204803,204897,204801,204802,204862,204801,204801,274433,70459398,331787,331777,331782,331777,331788,331777,331784,274469,331778,331777,331784,331777,331785,274472,331779,331777,331784,274475,274452,70459404,204804,274437,331778,331777,331781,331777,331782,274454,331779,331777,331782,274461,274449,70459403,204803,274437,331779,331777,331780,274455,274450,70459404,204802,274437,70459405,204801,274437,344065,135174,344065,204805,344065,204849,344065,204803,204840,344065,204802,204838,344065,204801,22618968076,204806,70389765,70389762,70389763,70389764,88285224,88285206,70389772,9295149531188,70389802,141951003,70389840,70389779,204803,204803,88346626,88346627,88346628,88285188,88285218,88285208,87298064,9299730759719,9299730759722,9299730759711,87298121,204894,204802,88346627,88346628,88285187,87298057,88285211,141950983,141950989,88285202,88285201,87298079,69537801,141951084,204830,204801,88346628,88285186,87298057,88285194,344102,204805,344065,135182,344065,135171,204802,344065,204803,204832,344065,204802,204827,344065,204801,22618968076,70389763,204803,204803,70389762,70389763,70389764,88285188,70389765,88285188,88285193,70389772,5790473981957,5790473981964,70389779,70389778,204804,204802,88346627,88346628,88285187,87298054,87298051,88285193,88285193,87298066,87298050,5790473981960,5790473981964,87298067,204823,204801,88346628,88285186,87298055,87298050,88285188,87298064,344079,204805,344065,135183,344065,135170,204803,344065,204802,204827,344065,204801,22618968078,70389762,204804,204802,70389763,70389764,88285187,70389765,88285188,88285191,70389776,5790473981957,70389775,204805,204801,88346628,88285186,87298054,87298051,87298063,344078,204805,344065,135186,344065,135169,204804,344065,204801,22618968066,70389761,204805,204801,88285186,70389765,344065,204805,344065,274444,339969,135173,274433,339969,22349549574,274437,344065,204801,270337,335873,552960] = 962072674304 := by decide +kernel
def c2 : K 962072674304 [4208,4209,2105,1053,527,66,268,269,135,17,9,5,3] [65538,65537,552961,135173,135169,552961,204804,6954140499970,552961,274434,274434,344065,88354821,552981,344068,552963,88354818,274435,552963,27146715138,552961,204803,204802,552961,274434,27163492353,274443,274433,274434,274433,552961,88285187,552961,274436,88285188,274456,552981,552971,274435,552976,274437,552978,552966,274441,274435,552966,274436,274433,204805,204801,88285186,274437,552984,274434,274435,552972,204803,204801,88285186,274437,274456,274435,274437,274434,552963,344065,204805,344065,552984,552978,344078,141901843,552967,344068,552977,87302153,36326088723,344074,344073,344073,552969,87302153,344068,552964,204810,344065,204803,87302149,87302159,141762562,87302158,552968,204804,344065,204801,274433,339969,70459397,344065,88354821,105971718,552961,135172,105971713,204805,204801,274436,274434,552961,22601207811,552961,274436,552961,552993,552971,105971713,274444,552984,274435,27182301187,552972,105971713,274436,204803,204801,204802,274434,274435,22601207811,9299730567169,274436,274433,105971727,274440,274457,27182301187,274438,27182301186,105971715,274436,552961,88215555,552961,204802,88215553,105971713,552982,552962,552965,105971716,204804,204802,331786,552961,331788,141889537,552965,552980,331784,141889537,331783,141889537,331780,141889537,552976,552984,27164475395,552970,27164475426,27164475397,552969,552979,27164475393,553073,552984,552972,204810,204802,204802,331784,141889537,331791,141762561,141762563,27164475399,27164475419,9304293834782,9304293834756,552986,105971713,204804,204801,204801,552974,274433,70459398,331788,552961,105971714,552961,552977,105971715,552970,331779,141889537,105971714,105971713,105971734,105971717,552963,331781,552961,552971,552975,105971713,274437,331779,141889537,331791,141832193,141832206,141832194,331781,141889537,105971723,552961,274437,331781,552961,552978,552962,105971716,70459394,204804,274437,105971718,274437,141762561,105971716,274437,105971720,552961,70459396,204802,274437,274441,27164475393,105971713,135174,135169,204805,204801,22601207810,274437,274434,552961,204803,204801,22601207810,274437,274434,274435,552961,88215554,204804,88215553,552977,88215556,552972,88215587,88215563,552975,204802,204802,553134,204805,204801,552988,553018,552980,204802,204801,204803,141762611,141762566,552992,204804,204801,204801,274433,70459398,331787,552967,331778,552976,331780,552979,274441,331778,331790,141832207,331780,552996,274437,552972,274437,70459404,204804,274437,331778,331785,331789,274454,141762561,331780,141762577,141762562,274440,274449,552969,70459396,204802,274437,70459405,204801,274437,135172,135169,135170,204803,204801,22601207810,274437,274434,274435,204804,204801,22601207810,274437,274434,141692929,88215554,88215554,204802,88215553,88215577,88215558,204856,36327002113,36327002145,36327002120,36327002114,36327002144,204805,204801,204948,204801,204803,204850,204801,204802,204836,204801,204801,274433,70459398,331787,331778,331789,331778,331786,331778,141889542,331780,274472,331778,331778,331781,331778,331783,274454,331779,331778,331783,274461,274449,70459402,204804,274437,274446,274446,274441,70459399,204803,274437,274446,274441,70459400,204802,274437,70459401,204801,274437,552961,344065,135174,344065,204805,344065,141951008,552962,204816,344065,204803,552994,204804,344065,204801,22618968078,204806,70389765,70389762,552961,70389764,141950998,552966,88285193,141950979,393221,36327071745,552977,88285188,70389784,141950983,141950981,393219,141950977,393230,36309176321,393224,141950977,36309176322,36309176332,141951020,552962,70389765,552971,70389775,204803,204803,88346626,88346627,88346628,88285188,87298057,141950979,393219,141950977,88285195,88285193,88285193,87298068,393219,141950977,36327071762,36327071755,36327071746,36327071751,87298068,36308324385,141951016,552980,204805,204801,88346628,88285186,87298057,88285188,552964,552989,344072,204805,344065,135184,344065,135171,204802,344065,204803,204824,344065,204802,141692929,204812,344065,204801,22618968074,70389763,204803,204803,70389762,70389763,70389764,88285188,70389765,70389774,70389774,70389772,204804,204802,36309176323,36309176324,88285187,36309176326,36309176322,36309176332,36309176332,204805,204801,88346628,88285186,87298055,87298063,344071,204805,344065,552970,135173,344065,135169,204804,344065,204801,22618968066,70389761,204805,204801,88285186,70389765,344065,204805,344065,274442,339969,135173,274433,339969,22349549574,274437,344065,204801,270337,335873,413696,65541,413697,135174,413697,204805,1782596699881474,204803,1782596699881474,552961,6963250462722,204804,204802,552975,552979,204802,204802,106110979,36344897573,552961,413697,204804,204801,274433,70459398,552983,413703,274437,141832222,413709,552961,274437,413703,70459394,204804,274437,413725,413711,274437,141762561,141762571,413697,274437,413703,552961,70459396,204802,274437,413697,135172,413697,135170,204803,1782596699881474,204804,1782596699881474,6963250462722,204804,204802,204867,204802,106110979,204843,204802,106110978,413721,204804,204801,274433,70459398,413745,413710,274437,413725,413711,274437,413713,413702,413717,274437,413703,70459394,204804,274437,413725,274437,102039560,413717,274437,413703,70459395,204803,274437,413725,274437,413705,70459396,204802,274437,413697,552961,27200126978,135173,88145921,204805,204801,106041345,204812,204801,204803,552992,204804,204801,204801,70389763,204806,70389765,552970,70389762,70389763,552971,88145921,70389765,204810,27181387782,27181387779,266253,266260,88145944,88145944,552971,204806,27182370822,552969,27182370819,27182370818,552971,27182370821,552983,22601072644,27182370827,553018,27182370821,27182370828,204808,204803,266243,266259,141762575,266245,22601072644,22601072671,22601072660,9299730432045,9299730432015,9299730432009,9299730432010,9299730432001,9299730432009,553036,204805,204801,22601072642,552975,88145921,204805,204801,135182,135170,135170,204802,204802,27164610563,204828,204802,27164610563,141692943,106041347,204802,204801,106041345,204813,204801,36344827905,204816,204801,204801,70389763,70389762,204804,6958704955395,70389762,70389763,70389772,70389762,26929725457,26929725442,26929725443,70389774,106233858,106233859,70389773,106233859,70389777,204811,6958704955395,36309176322,27181387778,36309176329,36309176323,36309176326,26929725451,26929725442,26929725443,26929725446,36309176329,106233858,106233859,26896302088,36309176329,106233858,36309176321,36309176338,27182370827,204803,204803,27182370819,27182370818,27182370829,27182370817,27182370827,26929725476,27182370855,27182370855,9303487741960,27182370849,27182370828,204809,204802,9304311730180,9304311730178,9304311730182,9304311730181,26929725452,26929725457,26929725444,26929725451,26929725443,26929725451,9304311730195,26358382613,9304311730209,9303487741959,9303487741954,9304311730183,9304311730201,9304311730190,204812,204801,26929725451,26929725442,26929725443,204910,26930708491,26930708491,26930708492,26930708481,26930708493,26930708490,204803,204804,106233863,106233867,106233872,204817,204803,106233864,106233873,9303739400205,204810,204802,204818,204801,552972,413697,135173,135169,413697,204804,204801,70389762,413697,204805,552976,70389765,552970,204806,552988,413708,204802,204804,27214020630,141762562,413712,552961,204804,204802,413708,274433,135174,274433,6967597793281,413697,135170,274433,135172,69406726,274437,106233858,106233862,106233869,413700,274437,106233859,36308193292,36308193282,106233860,413704,274437,106233860,413706,106233867,69406730,69406724,106233859,36309176332,36309176322,106233860,413704,141692929,274437,106233860,6967614832648,141692930,413700,106233867,141692935,69406728,69406723,106233860,36308193293,106233860,6967614832648,274443,274445,106233873,413700,552961,135172,274433,135170,69406726,274437,106233873,69406727,69406724,106041351,413711,204801,270337,52563974,274433,70459398,106233867,65543,413697,65538,135172,413697,135170,204803,1782596699881474,204804,1782596699881474,6963250462722,22583312386,204802,204802,106110979,456628502470590469,456628502470590472,204806,204802,106110978,456628502470590470,413700,204804,204801,274433,6894262550532,70459394,204804,274437,413702,274437,413702,274437,413701,70459395,204803,274437,413702,274437,413701,70459396,204802,274437,413697,135173,413697,135169,141623297,6963250462722,22583312386,204802,204802,106110979,456628502470590469,456628502470590473,9304293834754,141623297,413697,204804,204801,274433,6894262550532,70459394,204804,274437,413703,274437,36291280897,413700,274437,413701,141623297,70459396,204802,274437,413697,27200126978,88145922,135171,88145921,106041347,204802,204801,106041345,204811,204801,9304024416257,204812,204801,204801,70389763,70389762,204804,6958704955395,70389762,70389763,70389765,70389762,88145923,70389765,204809,6958704955395,27181387779,27181387778,266246,106172419,88145924,2381908131577864,27182370826,204803,204803,27182370819,27182370818,27182370822,27182370817,27182370823,22601072644,27182370821,27182370830,27182370830,27182370826,204807,204802,266244,266242,266248,22601072643,9303772758022,9303772758033,9303772758031,204811,204801,22601072642,1783705086722056,88145924,204805,204801,135181,36326932481,106041346,36326932481,204804,204801,204801,70389763,70389761,36326932481,27182370818,204804,204802,27182370820,27182370817,27182370823,9299730432004,27182370821,156101030524849618946,9299730432008,27182370821,27182370826,204808,204801,9299730432002,1783705086722056,36326932484,204805,204801,413706,135173,135169,413697,204804,204801,70389762,413697,204805,1764935794360324,70389765,70389768,6894262550534,204802,204804,413718,204803,204803,413712,204804,204802,413706,274433,26930642948,135170,274433,6967597793281,413697,135171,274433,2381912713789441,413697,135172,274433,135170,69406726,274437,69406741,69406724,106041349,413707,204801,270337,52563974,274433,70459398,552971,344065,409601,65542,344065,409601,135173,344065,409601,204804,5790455955458,413697,204805,27200266242,344065,409601,22618898434,413697,135172,70320129,27200196610,456628502453747718,70320133,88215553,413697,344065,409601,204801,6894297088003,52563972,135171,204806,5794785460229,22349414401,344065,204806,106041345,5794785460230,106041345,344065,413697,344065,274433,339969,405505,204801,270337,335873,135169,200705,266241] = 35184372088832 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 6552 [] c :=
  Cov.closed (cv w c0 (cv w c1 (ce w c2)))
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((6552 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G5443333333

namespace G543333333
def cls : Cls := mkCls 9 [3,3,3,3,3,3,3,4,5]
def K := ckG cls 2016 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [32,33,17,9,5,3] [274455,344067,88354820,344078,88354818,274434,204805,274436,27163492353,274444,274433,274434,274433,88285194,88285199,274436,274454,274446,274462,274434,274442,274433,204804,204801,88285186,274436,274449,274434,204809,204801,88285186,274436,274450,274434,344065,204804,344065,344086,344078,87302161,344078,344071,87302162,344067,204812,344065,204802,87302148,344067,87302155,87302146,204809,344065,204801,274433,339969,70459396,344065,88354820,135180,105971713,204804,204801,274435,274434,105971748,274445,274450,27182301186,105971719,274435,204803,204801,204801,274434,105971729,274443,274451,27182301186,105971713,274435,204805,88215553,105971713,105971728,88215561,88215559,105971713,204803,204802,27164475461,27164475409,27164475410,204894,204802,204801,27164475409,27164475416,105971741,204803,204801,204801,274447,70459397,105971727,105971729,105971731,274436,105971740,274436,27182301205,105971717,70459394,204803,274436,105971721,274436,105971734,70459395,204802,274436,274444,27164475393,105971713,135173,135169,204804,204801,22601207810,274436,274434,204803,204801,22601207810,274436,274434,88215554,204803,88215553,88215566,88215579,204812,204802,204865,204801,204863,204801,204802,204839,204801,204801,274433,70459397,331785,331781,331787,274447,331778,331788,274455,274443,70459399,204803,274436,331778,331783,274450,274444,70459401,204802,274436,70459401,204801,274436,135172,135169,135169,204803,204801,22601207810,274436,274434,88215554,88215553,204802,88215553,88215572,204823,204801,204867,204801,204802,204823,204801,204801,274433,70459397,331785,331777,331783,331777,331782,274455,331778,331777,331779,274450,274444,70459400,204803,274436,274441,274439,70459398,204802,274436,70459399,204801,274436,344065,135173,344065,204804,344065,204831,344065,204802,204820,344065,204801,22618968074,204805,70389764,70389762,70389763,88285201,88285198,70389770,70389809,70389775,204803,204802,88346626,88346627,88285187,87298055,88285196,88285189,87298063,204855,204801,88346627,88285186,87298055,88285187,344088,204804,344065,135180,344065,135170,204802,344065,204802,204814,344065,204801,22618968072,70389762,204803,204802,70389762,70389763,88285187,70389764,70389769,70389769,204804,204801,88346627,88285186,87298053,87298058,344068,204804,344065,135179,344065,135169,204803,344065,204801,22618968066,70389761,204804,204801,88285186,70389764,344065,204804,344065,274440,339969,135172,274433,339969,22349549573,274436,344065,204801,270337,335873,413697,65542,413697,135173,413697,204804,1782596699881474,204803,1782596699881474,6963250462722,204803,204802,204823,204802,106110978,413710,204803,204801,274433,70459397,413714,274436,413706,413707,274436,413699,70459394,204803,274436,413716,274436,413702,70459395,204802,274436,413697,135172,413697,135169,204803,1782596699881474,6963250462722,204803,204802,204829,204802,106110978,413706,204803,204801,274433,70459397,413722,413707,274436,102039557,413708,274436,413702,70459394,204803,274436,413700,274436,413700,70459395,204802,274436,413697,27200126978,135172,88145921,204804,204801,106041345,204807,204801,204802,204819,204801,204801,70389763,204805,70389764,70389767,70389762,88145926,70389764,204806,27181387781,27181387778,266248,88145932,88145934,204811,27182370821,27182370823,27182370817,27182370825,27182370839,27182370826,27182370835,27182370823,204804,204802,266243,266254,22601072643,22601072664,22601072646,204848,204801,22601072642,88145930,204804,204801,135177,135170,135169,204802,204802,27164610562,106041351,204802,204801,106041345,204809,204801,204801,70389763,70389761,204804,6958704955394,70389762,70389762,26929725450,26929725442,26929725445,70389765,70389768,27182370821,204803,204802,27182370819,27182370817,27182370821,26929725450,27182370818,26929725447,26929725447,27182370827,27182370826,27182370824,204806,204801,26929725449,26929725442,204834,26930708489,26930708489,26930708481,26930708488,26930708488,204803,204803,204821,204802,204811,204801,413704,135172,135169,413697,204803,204801,70389762,413697,204804,70389774,204806,413718,204802,204803,413708,204803,204802,413703,274433,135173,274433,6967597793281,413697,135170,274433,135171,69406725,274436,413700,274436,413702,69406734,69406723,274441,274439,413708,135171,274433,135170,69406725,274436,69406735,69406723,106041347,413704,204801,270337,52563973,274433,70459397,65548,413697,65537,135172,413697,135169,204803,1782596699881474,6963250462722,22583312385,204802,204802,106110978,413698,204803,204801,274433,6894262550531,70459394,204803,413700,70459395,204802,413700,27200126978,88145921,135171,88145921,106041346,204802,204801,106041345,204805,204801,204801,70389763,70389761,204804,6958704955394,88145922,27182370821,204803,204802,22601072646,204810,204801,22601072642,88145924,204804,204801,413700,135172,135169,413697,204803,204801,70389762,413697,204804,1764935794360323,6894262550532,204802,204803,413700,204803,204802,413700,274433,26930642947,135170,274433,6967597793281,413697,135171,274433,135170,69406725,69406733,106041347,413701,204801,270337,52563973,274433,70459397,344069,409601,65541,344065,409601,135172,344065,409601,204803,5790455955458,413697,204804,27200266242,344065,409601,22618898434,413697,135171,70320129,27200196610,456628502453747717,88215556,413697,344065,409601,204801,6894297088003,52563971,135171,204805,344068,204805,106041345,344069,413697,344065,274433,339969,405505,204801,270337,335873,135169,200705,266241] = 68719476736 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 2016 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((2016 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G543333333

namespace G53333333
def cls : Cls := mkCls 8 [3,3,3,3,3,3,3,5]
def K := ckG cls 640 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] [204826,413708,204802,204801,274433,70459396,413713,274435,413701,70459394,204802,274435,413697,135173,88145921,204803,204801,106041345,204808,204801,204801,70389770,88145927,70389763,204808,22601072665,27182370825,27182370824,204806,204801,22601072642,88145928,204803,204801,413702,135171,135169,413697,204802,204801,70389762,413697,204803,204812,27214020616,413702,204802,204802,413699,274433,135172,274433,6967597793281,413697,135170,274433,135170,69406724,69406730,106041346,413700,204801,270337,52563972,274433,70459396,344068,409601,65540,344065,409601,135171,344065,409601,5790455955459,413697,344066,409601,22618898434,413697,135170,70320129,27200196610,413698,344065,409601,204801,6894297088003,52563970,135171,344068,413697,344065,274433,339969,405505,204801,270337,335873,135169,200705,266241] = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 640 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((640 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G53333333

namespace G4333333
def cls : Cls := mkCls 7 [3,3,3,3,3,3,4]
def K := ckG cls 231 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] [344092,204802,135172,70320129,70320140,88215553,344077,135170,135169,344065,204807,52563972,344078,204803,5794785460229,344066,52563970,135170,204803,204805,88215553,344065,274433,339969,65539,274433,339969,135170,274433,339969,18037669891,344065,135171,344065,22618968067,344066,274433,339969,204801,270337,335873,135169,200705,266241] = 2097152 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 231 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((231 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G4333333

namespace G44333333
def cls : Cls := mkCls 8 [3,3,3,3,3,3,4,4]
def K := ckG cls 720 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] [204829,483351,204803,204801,483329,274433,70459396,274450,123936769,274441,483329,70459395,204801,135173,88145921,204803,204801,483343,70389775,483336,88145921,70389763,204810,22601072661,483366,88145921,204803,204801,135178,135169,204803,204801,204802,204801,70389762,204804,70389770,204808,31745773589,204804,204819,204802,204818,204801,483329,274433,135172,274433,274448,274446,69406733,123867148,274435,69406740,31744790531,274438,483334,135171,274433,135169,69406724,204806,270337,52563972,274433,70459396,344070,65541,344065,135172,344065,204803,204802,5790455955458,204804,204808,88285186,344070,204803,135171,344065,135169,123797505,5790455955458,204804,123797515,344065,204803,22618898434,135171,70320129,88215569,70320144,70320140,135187,31745703937,88215554,31745703937,344086,135171,135169,344065,204809,52563973,5794785460233,344072,204804,5794785460226,22349414401,31710248961,5794785460227,344068,204804,344068,52563970,135171,204804,2081672738701314,2081672738701323,344069,204804,2081672738701315,2081672738701316,344066,52563971,135170,204804,204806,88215553,344065,483329,274433,339969,65540,274433,339969,135171,274433,339969,18037669895,344065,135172,344065,52494339,22618968066,52494340,344067,274433,339969,204801,270337,335873,135169,200705,266241] = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 720 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((720 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G44333333

namespace G444333333
def cls : Cls := mkCls 9 [3,3,3,3,3,3,4,4,4]
def K := ckG cls 2223 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [32,33,17,9,5,3] [274461,483333,548865,344065,88354820,344070,483335,552961,483329,204805,274436,274439,274433,123936769,552969,88285199,274442,31763669003,31763669002,552966,274436,552979,274435,274433,483338,548865,344065,204804,344065,344074,483338,87302159,141762570,344067,9308892045314,483339,552961,483329,274433,339969,70459396,344065,88354820,135184,204805,274436,274435,552961,274454,552991,274436,552961,274435,204804,204801,123867137,274434,123867175,274435,274433,123867164,274436,274434,123867137,552961,204805,88215553,88215567,552972,552979,88215555,204819,31763599361,31763599370,31763599373,31763599367,31763599428,552961,204804,204801,141762583,552998,204803,204801,204801,552974,274439,70459397,274471,141762561,141762574,274446,124063756,36023111681,274455,552965,70459395,204802,274436,552980,274439,70459406,204801,274436,483329,548865,344065,135173,344065,204804,344065,483343,204802,344065,204802,141692929,483342,22618968066,204805,70389764,70389762,483329,483343,70389768,31745773589,483333,70389764,204803,204802,36309176322,36309176323,88285187,36309176333,88285187,36057649154,36309176328,31763668996,36309176321,31763668993,36309176334,483329,344065,204804,344065,552969,483329,274433,339969,135172,274433,339969,22349549573,274436,344065,204801,270337,335873,65543,135174,204805,274444,552968,204804,274451,274446,274433,552969,204805,553003,552969,552968,204812,204802,8131498344457,8131498344461,8131498344455,141762586,141762571,553038,204804,204801,552961,204803,204801,274433,70459397,274463,274458,552961,70459395,204802,274436,552970,274449,70459396,204801,135173,135169,123797505,204803,141692951,123797505,141692929,204805,22600089602,22600089609,31727878154,9299729448999,123797582,204802,204802,204801,9231009972225,123797525,123797532,204804,204801,204802,204801,123797505,274433,70459397,123797519,274440,31745703957,123797509,274436,70459394,204803,274436,274463,31727878145,274446,123797505,70459396,204801,552961,135174,88145921,204804,204801,552976,204803,204801,204801,70389798,88145924,88145921,88145931,552968,70389764,552965,70389763,70389761,88145930,70389764,204806,88145930,88145921,88145931,88145932,88145935,8131246686209,141762566,141762576,88145923,8131246686261,8131246686265,8131246686215,88145966,88145943,552971,204805,141762576,553059,204804,204801,552983,22601072642,552983,22601072643,552982,88145930,204804,204801,135177,31763529729,204804,204801,31763529743,204802,204801,204802,31763529748,70389763,31763529729,204804,204801,36309176323,36309176330,31763529753,31763529736,36309176327,36309176347,36309176331,36309176333,36309176321,31763529735,36309176324,204815,266245,266251,266259,204939,204802,266243,141824010,266244,141824010,8131499327491,8131499327552,8131499327501,8131499327495,204833,204801,266244,8131499327500,8131499327512,8131499327501,8131499327495,8131499327499,31763529750,204804,204801,552969,135173,135169,204804,204801,204802,204801,204803,204801,70389762,204805,70389779,204807,36309176339,204813,204857,204824,204803,204824,204802,204826,204801,552961,135172,135169,135169,204803,204801,70389762,70389761,204804,552983,70389764,204809,553005,204803,204802,204823,204801,274433,135173,274433,274471,274454,141692957,274436,2383071782699019,141692929,274446,69406736,36308193301,124059659,36308193281,274446,36005281803,274447,69406748,36308193283,274437,274450,552967,135171,274433,135170,69406725,274436,274449,69406748,69406723,274441,135182,274433,135169,69406725,204807,270337,52563973,274433,70459397,483335,548865,344065,65542,344065,135173,344065,204804,204802,483329,5790455955458,204805,483338,204803,88285187,483339,344065,204804,135171,344065,135170,141623297,204803,5790455955458,204805,141623313,204804,88285186,344073,204804,483329,22618898434,135172,70320129,483350,70320132,88215553,70320158,70320146,483335,483346,135176,36309106689,88215555,36309106689,22080061450,36057514014,36309106689,31763599377,36309106692,31763599361,36309106711,2383076094312450,483335,344065,135172,135169,344065,483342,204801,52563974,5794785460235,5794785460228,483334,5794785460228,344067,204805,5794785460226,5794785460237,22349414402,123936777,5794785460228,344069,483329,204805,5794785460228,5794785460229,344066,52563970,135172,204805,2380739901456386,2380739901456393,156177311343066677253,9299478773761,156177311343066677250,2380739901456388,344069,204805,123867137,2380739901456388,9299478773761,123867137,344065,204805,2380739901456388,2380739901456389,344066,483329,52563972,135170,204805,204812,88215553,344065,552961,483329,274433,339969,65541,274433,339969,135172,274433,339969,18037669900,344065,135173,344065,52494340,22618968066,52494341,344071,274433,339969,204801,270337,335873,135169,200705,266241] = 68719476736 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 2223 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((2223 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G444333333

namespace G55333333
def cls : Cls := mkCls 8 [3,3,3,3,3,3,5,5]
def K := ckG cls 1080 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] [204834,483340,483346,204803,204801,483329,274433,70459396,274446,123936769,274438,483329,70459395,204801,135173,88145921,204803,204801,483338,483348,70389763,483337,88145921,70389763,204807,483377,88145921,204803,204801,135176,135169,204803,204801,204802,204801,70389762,204804,204810,204817,204808,204802,204811,204801,483329,274433,135172,274433,123867168,274435,31744790541,483333,135171,274433,135169,69406724,204803,270337,52563972,274433,70459396,344067,65541,344065,135172,344065,204803,5790455955458,204804,344070,135172,344065,135169,123797505,5790455955458,204804,123797510,344065,204803,22618898434,135171,70320129,135185,31745703937,88215554,31745703937,344073,135171,135169,344065,204802,52563973,5794785460233,344068,344066,52563970,135171,204804,344068,204804,344068,52563971,135170,344068,483329,274433,339969,65540,274433,339969,135171,274433,339969,18037669891,344065,135172,344065,22618968067,344066,274433,339969,204801,270337,335873,135169,200705,266241] = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 1080 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1080 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G55333333

namespace G544433333
def cls : Cls := mkCls 9 [3,3,3,3,3,4,4,4,5]
def K := ckG cls 3765 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [64,130,262,2104,2105,1053,527,33,136,274,1100,1101,551,69,35,9,5,3] [274454,483335,274434,274433,483342,274442,483335,483343,274434,274434,483333,204805,274436,27163492353,274446,274433,123936769,274442,274433,274433,274464,274471,274433,274451,274481,274434,274448,274433,483341,204803,204801,483329,274434,274433,483354,274435,274441,483345,483341,274434,274434,483336,204805,483460,204802,204802,483329,483352,483339,483351,204804,204801,483339,483352,483342,483396,204802,204801,204802,123936812,123936779,123936781,483329,274433,70459397,483357,274436,483339,70459400,204803,274454,483344,70459396,204801,274436,483340,135174,105971713,204804,204801,123867137,274434,274433,274433,31745773592,105971727,105971724,123867143,274435,274433,27182301189,123867149,105971713,123867137,204803,204801,204801,274434,274433,274433,105971730,274449,27182301209,274465,274433,27182301186,105971720,274435,274433,204810,105971727,105971775,105971731,105971740,204803,204802,27164475482,27164475409,27164475411,204936,204802,204801,27164475413,27164475414,105971763,204803,204801,204801,105971727,105971736,274433,70459397,105971739,274436,105971725,274436,27182301211,105971714,70459394,204803,274436,105971717,274436,105971735,70459395,204802,274436,274454,27164475393,105971713,483329,135172,135169,483329,204803,204801,483329,274434,274433,483361,274435,274444,483344,274434,274434,483331,204805,123936810,123936779,483500,204802,204802,483329,483352,483339,483341,483345,204804,204801,483346,483346,483386,204802,204801,204802,123936800,123936770,483332,274433,70459397,483353,483339,274442,483354,274436,483340,70459394,204803,274436,274441,123936769,274439,483332,70459396,204801,274436,135177,204805,204844,204802,123867137,123867166,204802,204802,204801,204838,204801,204858,204801,204802,204830,204801,204801,70389834,70389793,70389762,70389773,70389761,70389814,204817,31745773610,31745773575,31745773611,31745773570,31745773587,31745773574,31745773570,31745773577,31745773572,31745773613,31745773579,204810,204801,123998322,204912,123998226,123998358,205057,204802,31728078901,204986,204801,123998232,205044,204826,204803,204819,204802,204822,204801,483344,135171,135170,483329,204802,204802,483329,483348,204804,204801,483343,483352,204802,204801,204802,483340,70389763,483329,204804,483329,70389770,483339,483339,70389762,70389762,483331,483347,70389764,204808,266245,483329,483337,483345,483346,266243,123998209,483375,483353,483339,483372,483343,483348,483340,204803,204802,266243,123998209,266255,123936769,123936782,123936770,483423,204805,483336,204817,204803,483341,204804,204801,135180,135169,204804,204801,483350,204802,204801,204802,123936791,483329,70389762,204805,70389764,483335,70389762,70389762,483340,483353,70389769,31745773588,483345,70389764,204807,204802,266242,266254,123936783,483526,204805,483354,204816,204803,483367,204804,204801,135180,135169,135170,204802,204801,204802,204814,204801,204801,123867137,70389762,70389762,204803,204802,70389762,70389762,70389765,70389761,70389808,70389769,70389769,204807,204801,31745773571,31745773570,31745773570,31745773584,31745773618,31745773579,31745773570,31745773575,204808,204855,204803,204821,204802,204817,204801,483336,274433,135173,274433,483359,274436,274491,483345,69406729,274446,483355,274436,135190,274433,135171,69406725,274447,69406734,123867142,274436,69406735,69406722,31744790534,274439,483340,135172,274433,135169,69406725,274436,204812,270337,52563973,274433,70459397,413702,479233,65541,413697,479233,135172,413697,479233,204803,413697,479233,413712,483331,413698,479233,204805,413721,123936782,123936779,123936781,413713,413717,483329,204802,204802,483329,31781494787,483330,413697,479233,274433,70459397,483344,124145666,483343,413697,274436,413700,483329,413697,70459394,204803,413700,483329,413697,135174,204805,413727,204821,204802,123867137,123867161,106110978,123867155,204802,204802,204801,106110983,413708,204803,204801,413697,413720,70389774,27182370844,70389790,70389761,27182370818,413705,70389763,413697,413734,70389764,413701,70389764,413719,204805,31745773582,122949650,31745773598,31745773569,31745773607,106110977,106110987,31745773574,31745773570,31745773587,31745773571,31745773570,31745773579,31745773569,31745773627,31745773598,31745773575,31745773587,31745773580,204804,204801,106110996,106110989,123998224,413809,204804,413697,31798333459,413698,413721,413725,413717,413721,204805,413735,204802,204803,413708,204803,204802,413710,483329,135171,135170,483329,204802,204802,483329,8136062865411,483330,31781425154,204802,204801,106041345,483331,70389763,483329,204804,483329,2082836658196483,483330,483343,483333,8136080625669,204803,204802,483364,204805,483350,204809,204803,483335,204804,204801,413700,479233,274433,135173,274433,483355,413697,274436,413712,483329,413697,69406744,413712,274436,413700,274436,413702,483337,413697,135170,274433,135171,69406725,413700,69406730,123867138,413704,483329,413697,204801,270337,52563973,274433,70459397,65541,135174,204805,204803,204802,413697,204803,413726,413719,413707,204805,106111028,204914,204801,106110985,106110988,413756,204804,413697,413717,413725,413735,204805,204802,204803,413697,135172,135170,123797505,204802,204804,204802,123797505,123797697,204804,204801,123797538,123797515,123797548,123797512,204820,123797528,123797566,123797530,204817,204802,31727878197,31727878164,31727878156,123797558,204805,204802,123797505,204804,135171,135170,135169,204802,106041346,204802,204803,204953,204980,204801,204895,205018,204802,204872,204801,204863,204802,204803,204804,413697,135172,135169,413697,204803,413727,413787,413717,413725,413735,204805,106111080,106110990,204964,204801,106110994,106110997,413755,204804,413697,413710,413725,204805,204802,204803,413697,135174,70320129,413724,413723,70320178,413713,135171,31745703937,31745703983,31745704037,31745703984,31745703967,31745703946,31745703952,135190,135171,135169,106041439,106041369,106041367,106041381,106041360,123994132,31441813528,123994149,123994144,123994152,31441813508,414022,135171,135170,413697,413722,31798329347,413710,31798329369,413698,31798329366,122945540,413700,413717,413732,413724,413737,413744,413709,413717,413815,135173,135169,413712,413709,413724,135170,135169,135171,413709,413717,135171,135169,135170,106041395,413697,204801,52563974,413756,204811,413734,204811,123994156,106110986,413723,204805,52563975,135172,204805,413715,204811,106111016,413707,204805,52563976,135171,204805,123994142,122945540,204816,106041345,106041363,204805,413702,52563973,135169,204805,483329,65540,65538,483329,135171,135170,483329,204802,8136044969986,204802,483329,18019909635,483329,204804,483329,533206184498495491,483330,483335,2082836640301061,204803,204802,483346,204805,204802,483329,204804,31781355522,135171,135169,105971713,204803,18019909635,8126918164481,204804,204801,27164475395,105971730,204804,204801,105971726,204805,204802,204803,105971713,483329,70320131,483329,135170,70320129,483355,70320132,483357,483350,483333,8136080556041,135170,27182301185,27182301234,27182301194,27182301194,27182301187,27182301258,483329,135173,135169,483341,483362,483353,135177,135169,135171,123867159,483350,135172,135169,135169,483342,204804,52563974,31781552141,483337,31781552132,483344,262149,483329,31781552139,106168321,483329,204820,31781552132,31781552136,123936770,262149,123994113,31781552131,483340,204805,262149,483329,31781552131,483330,483345,204808,52563975,135172,204805,204815,123867137,204812,204812,483333,52563972,135170,204805,204812,52563977,135169,204805,413697,479233,274433,65542,274433,135173,274433,483346,413697,135170,274433,135171,413712,483329,413697,18037669890,135174,52494341,52494338,483329,413697,483344,413697,52494346,413713,483334,413697,52494341,135171,135171,70451202,70451203,413697,70389764,413714,31745773606,413705,413712,483329,413697,274433,135173,274433,65549,274433,65539,135170,274433,135171,413710,135171,274433,135170,123797505,413705,18037669890,52494339,135171,135171,52494338,52494339,413697,70389764,52494341,413700,52494345,413706,52494341,135172,135170,31727878147,31727878148,70389763,31727878150,31727878146,31727878156,31727878156,413697,274433,135173,274433,483338,413697,204801,270337,65541,204801,270337,17768251398,204805,274433,135169,200705,266241] = 68719476736 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 3765 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((3765 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G544433333

namespace G54433333
def cls : Cls := mkCls 8 [3,3,3,3,3,4,4,5]
def K := ckG cls 1215 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] [413731,274434,204804,106111005,413709,204802,204801,413697,274439,70459396,413710,274435,413706,70459394,204802,274435,274437,106110977,413697,135173,204804,204821,204801,106041345,204811,204801,204801,70389779,70389774,70389761,70389778,204811,27182370827,27182370824,27182370817,27182370841,27182370829,27182370823,204803,204801,204850,204817,204802,204810,204801,413702,135171,135169,413697,204802,204801,413697,70389763,413697,204803,413697,413710,413698,204804,413711,204802,204802,413700,274433,135172,274433,413714,274455,413703,135170,274433,135170,69406724,69406731,106041346,413700,204801,270337,52563972,274433,70459396,65545,135173,204804,204803,204802,204828,204853,204801,204822,204802,204803,135172,135169,105971713,204802,27164475420,105971745,204803,204801,105971723,105971727,204804,204802,105971713,135171,135169,135169,204802,204852,204852,204801,204814,204802,204803,135173,70320129,70320172,135177,27182301185,27182301248,135170,135170,135169,135265,135169,135197,135169,135170,135186,135169,135169,204812,52563973,204834,204820,52563971,135171,204810,204809,52563972,135170,204804,204809,52563975,135169,204804,413697,65540,65537,413697,135171,135169,413697,18019909635,413697,204805,413698,70320130,413697,135170,70320129,413712,413698,413701,135172,135169,413707,413706,135170,135169,135170,413700,204801,52563973,106168338,413698,204809,413703,204804,52563973,135171,413703,52563972,135169,274436,65541,274433,135172,274433,413705,135170,274433,135170,413706,18037669890,135173,52494340,52494338,413697,413713,52494340,135171,135170,70451202,70451203,70389763,413724,274433,135172,274433,65544,274433,65538,135170,274433,135170,135174,274433,135169,105971713,18037669890,52494338,135171,135170,70389766,135178,135169,70389764,274438,135172,274433,413700,204801,270337,65540,204801,270337,17768251397,274436,135169,200705,266241] = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 1215 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1215 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G54433333

namespace G74433333
def cls : Cls := mkCls 8 [3,3,3,3,3,4,4,7]
def K := ckG cls 1568 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] [413729,204805,106110997,413698,274434,70459396,413708,413698,413698,135173,204804,204813,204801,106041345,70389777,204822,27182370827,204823,413707,274434,135172,274433,413707,413701,413698,204801,270337,65545,135173,204804,204803,204820,204825,135175,135169,105971713,27164475415,105971721,204805,105971714,135174,70320129,135182,27182301185,27182301201,135173,135169,204814,52563973,413718,274434,65541,274433,135172,274433,413703,413698,18037669890,135173,52494340,413698,413706,413701,274433,413701,204801,270337,135172,200705,266241] = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 1568 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1568 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G74433333

namespace G65433333
def cls : Cls := mkCls 8 [3,3,3,3,3,4,5,6]
def K := ckG cls 1782 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] [274477,274434,204804,204852,204801,204814,204801,204801,274434,70459396,274446,274438,70459395,204802,70459398,204801,135175,204804,204820,204801,204810,204801,204801,70389781,70389774,70389761,70389778,204806,204856,204801,204821,204812,204802,204806,204801,135174,135169,204803,204801,204806,204801,204801,70389763,204804,70389763,204811,204801,204815,204808,204802,204806,204801,135172,135169,135169,70389763,70389761,204805,274444,135172,274433,135204,274433,135170,135174,274433,135169,204803,270337,52563972,274433,65545,135173,204804,204803,204802,204827,204834,204801,204812,204802,204803,135172,135169,204803,204802,204850,204815,204801,204813,204802,204803,135171,135169,135169,204836,204820,135176,70320129,135201,135170,135242,135170,135169,135191,135169,135188,135169,135170,135174,135169,135169,204803,52563973,204818,204807,52563971,135171,52563977,135170,52563977,135169,65544,65537,135172,135169,204803,18019909634,204804,204810,135172,135169,135169,18019909635,204804,204811,70320133,135171,70320129,135181,135170,135169,135186,135169,135179,135169,135170,135174,135169,135169,204802,52563973,52563984,135171,52563977,135170,52563975,135169,65542,65537,65537,70320131,70320129,135173,135169,204815,52563973,274456,65541,274433,135172,274433,135176,274433,135170,135174,274433,135169,18037669891,135173,52494340,135183,135170,70389766,135178,135169,70389763,274436,135172,274433,65541,274433,65538,18037669893,52494338,274436,65543,274433,65537,18037669892,52494337,274435,204804,270337,65540,204801,270337,135172,200705,266241] = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 1782 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1782 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G65433333

namespace G44443333
def cls : Cls := mkCls 8 [3,3,3,3,4,4,4,4]
def K := ckG cls 1280 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] [413721,479233,204804,106110989,483334,413697,479233,483340,413706,479233,204804,413703,123936787,413697,483329,413697,135173,88145921,204803,204801,106041345,123936778,106041345,483329,483344,88145921,483342,204804,22601072663,483367,88145921,204803,204801,483338,413700,479233,135173,483355,483367,483343,483354,413697,479233,135172,135169,413720,123867157,123867152,413707,483329,413697,204801,52563973,413722,204804,483339,413697,52563972,135169,204804,344070,409601,475137,65542,135173,483337,344065,135184,135170,105971713,105971739,483329,344065,135171,135169,344065,8140410126337,483371,344065,52494339,344065,483344,483335,344078,135173,123867174,27164475405,88215553,31512002562,27164475394,31763599361,27164475402,27164475401,27164475394,27164475401,27164475399,27164475434,483339,344065,135172,344065,483348,2083945028059137,483329,344065,2083945028059137,344095,483329,483342,2083945028059138,2083945028059139,344065,135173,344075,483329,135171,135170,344082,413697,479233,344065,409601,204801,65541,204801,413711,344065,123797518,344078,413702,344065,483329,413697,344065,135169,200705,34668549,204801,52563973] = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 1280 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1280 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G44443333

namespace G444443333
def cls : Cls := mkCls 9 [3,3,3,3,4,4,4,4,4]
def K := ckG cls 4032 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [8,9,5,3] [483360,548865,344065,483339,344066,552961,483329,204805,552973,552986,552983,552991,483329,548865,344065,204804,344065,483336,344066,483329,344075,2083945027076101,483332,344076,141762568,141762576,344067,483335,552961,483329,552980,552968,344073,344083,552968,483329,548865,204805,483350,483340,88285186,483329,36327071766,36327071753,483335,483339,483349,483343,552961,483329,344065,204804,344065,552979,483329,548865,483342,552961,483329,135174,105971713,204804,204801,123867137,105971733,123867149,123867156,105971721,123867137,552961,204805,88215553,105971713,88215565,552968,105971713,88215555,204809,31763599361,31763599372,31763599361,27164475398,31763599364,27164475394,31763599364,9304293834783,31763599382,552961,105971713,204803,204801,204801,2384115996426242,552980,105971713,105971736,552968,552988,105971713,204805,553167,105971713,204804,204801,105971744,105971719,105971729,552967,552985,552978,105971713,204805,105971727,105971721,141762576,105971713,141762574,105971784,552961,204803,204802,552977,552980,552988,552979,27164475393,552970,105971716,483329,548865,344065,135173,344065,8140410126337,483329,344085,344065,123936778,344066,344065,344086,344073,344065,8067074818069,344174,344079,344074,344065,344088,483335,204804,483329,483346,344066,8067074818050,483388,344065,483352,344066,483329,483345,344067,2083945028059141,483330,8140410126338,204803,204802,123936821,123936779,31511871499,31763669025,31763669000,31763668993,31763669017,31511871493,31763668997,31511871490,31763668994,31511871489,483329,344065,8140410126337,552961,483329,135174,552975,344084,123867155,123867147,344070,552961,553066,552982,552989,552996,552979,344065,344090,344074,344065,552966,552988,344067,552969,552979,552989,344065,483329,548865,135172,135170,483358,483352,483343,483340,141692951,141692943,141692968,141692957,483329,483345,88215554,483329,88215577,88215562,88215553,483334,483339,483343,483340,88215553,36327002164,36327002147,36327002122,36327002119,36327002181,483329,483344,483343,483340,483395,483346,483333,483355,483337,483348,552961,483329,344065,135172,135169,344065,483351,344066,483329,483348,552961,483329,483343,548865,552965,483329,344065,204801,52563974,483351,483339,344071,204805,141692929,141692960,344065,483329,204805,483346,483358,88285186,483329,344071,552961,483329,52563972,135170,204805,483358,548865,483339,548865,204805,88215553,344065,413697,479233,544769,344065,409601,475137,65543,135174,552991,413697,552983,344065,409601,135171,135171,123797505,123797537,106041346,123797534,344065,123797538,344066,344065,552967,413697,135171,135170,413697,9313222459393,27200196610,9313222459394,413697,344065,409601,552987,413697,344075,409601,52494341,344110,344085,344074,344065,552966,413697,52494340,413697,552975,6963268222984,552988,22601072643,552969,413697,344065,409601,413727,344065,552961,52494341,552992,344065,413697,344065,135174,31727878156,344102,344091,344069,344065,31727878154,31727878145,141692929,141692946,344078,141692957,344067,141692937,31727878149,106041345,36093231106,106041353,8131499327493,8131499327489,106041346,106041356,106041353,106041361,106041393,31727878147,36344827905,31727878164,8131499327491,36344827905,8131499327531,8131499327496,8131499327489,36344827908,31727878148,31727878146,31727878163,31727878145,8131499327491,8131499327530,8131499327496,8131499327489,8131499327492,9170863718435,9170863718428,344069,31727878148,344065,2365420003786755,344114,31727878149,344108,31727878150,31727878157,344088,31727878149,31727878162,8131499327533,8131499327489,344071,552961,413697,135173,413697,552980,2384184985321479,552961,413697,2384184985321473,413721,121831437,413698,121831426,552961,533772501706145794,413697,27200196610,8144652664835,88215553,2384184985321475,413697,413717,413717,413719,413713,413725,552962,552988,2384184985321474,2384184985321475,552992,552973,413697,8144652664837,552985,413697,2384184985321473,344065,409601,135174,413747,344065,552961,135171,135171,553004,344065,413697,344065,483329,548865,413697,479233,344065,409601,204801,65542,204801,483357,413697,344065,204805,413720,344065,483329,413697,344065,51511326,413720,344065,141623297,204805,9308856254466,141623317,344065,413697,344065,483350,413697,344065,552961,483329,413697,344065,135169,200705,34668550,204801,52563974] = 68719476736 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 4032 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((4032 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G444443333

namespace G644443333
def cls : Cls := mkCls 9 [3,3,3,3,4,4,4,4,6]
def K := ckG cls 6000 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [64,130,262,2104,2105,1053,527,33,17,9,5,3] [483352,344068,483348,344066,344073,483329,204805,88285219,483495,204803,204801,483329,88285189,483329,483357,483348,344065,204804,344065,483352,344066,483329,483345,344067,2083945027076101,483330,344080,344075,344065,344086,344069,483331,204802,344065,204802,344071,123936796,123936782,123936770,483329,344116,344087,344075,344065,483329,204804,483329,483345,344065,483346,204806,483349,483345,483363,88285186,483329,483375,483343,483351,483339,204803,204802,88285202,88285193,483393,344065,204804,344065,483348,483341,483330,135174,105971713,204804,204801,123867137,105971739,105971724,123867155,123867158,105971719,123867137,204803,204801,204801,105971724,105971779,105971724,204811,88215553,105971713,88215569,88215563,88215553,105971713,88215555,204805,31763599361,27164475412,31763599371,31763599368,31763599361,27164475396,31763599364,27164475394,31763599362,31763599438,204802,204802,204801,27164475412,27164475405,105971752,204803,204801,204801,105971738,105971746,105971740,105971727,105971726,105971767,204805,27164475429,205067,204801,27164475398,105971848,204804,204801,105971746,105971723,105971740,105971760,204805,105971743,105971729,105971733,105971804,204802,204803,105971721,105971749,204803,204802,27164475460,105971715,483329,135172,135169,483329,204803,204801,483329,22601207811,483329,483348,483331,88215554,483329,204802,88215553,483342,483342,483330,483330,204804,204801,2083945027076098,483363,204802,204801,204802,483332,483507,204804,483329,483343,483347,483331,204808,483352,483344,483351,483339,483363,483345,483335,204804,204802,483375,204805,483344,483345,483348,483362,483348,483341,483330,204802,204803,483335,204804,204801,344068,135173,344065,8140410126337,483329,344090,344078,344065,123936801,344066,344065,344088,344075,344065,8067074818104,8067074818053,344182,344083,344078,344065,344082,483331,204804,483329,483344,8067074818051,483363,344065,483348,483341,483330,8140410126338,204803,204802,123936805,123936775,31511871491,31763669021,31511871507,483329,344065,8140410126337,135171,344065,135170,204802,344065,204802,204806,344065,204801,123867137,344082,344092,344075,344065,344073,344165,344078,204823,344093,344066,344082,344205,344086,204825,204801,344105,204808,88285294,88285198,88285185,88285202,204917,204802,88285190,204810,204801,88285188,344070,204804,344065,483332,135174,344108,123867162,123867151,344068,344101,344401,344098,344078,344065,344082,344102,344108,483329,135170,135171,483329,483341,344068,483348,483343,483345,483357,483356,344065,483361,483331,344068,135172,135170,483351,483350,483358,483345,483338,483432,483363,88215554,483329,88215585,88215566,88215553,483330,483343,483345,483338,88215553,483537,483348,483345,483338,483365,483344,483333,483346,483336,135170,135170,135170,123867183,123867138,88215562,88215574,88215568,31763599402,31763599364,31763599364,483382,344065,135172,135169,344065,483349,483336,483330,344068,204801,52563974,483363,483343,344071,204805,344102,483329,204805,483344,483356,344066,52563970,135172,204805,344071,204805,123867137,344068,204805,344072,483329,52563972,135170,204805,204812,88215553,344065,413697,479233,65541,413697,479233,135172,413697,479233,6963250462723,483329,413698,479233,413722,413713,413714,483329,413698,479233,204805,483349,413698,479233,483330,413697,483330,413697,27200126978,483329,135171,88145921,31781425154,483330,88145938,123936789,88145962,483332,204806,483345,483335,483331,483349,483341,483330,483330,483333,88145921,413700,479233,135174,413735,413707,123867170,123867151,123867153,123867165,413724,413722,413721,413713,413718,413753,413720,413711,413715,413757,483329,135170,135171,483329,31781425155,483330,483362,483331,483337,413700,479233,135173,135169,483349,413706,479233,413717,483331,413697,483345,413697,413722,413702,483333,413697,135170,135169,135171,413700,483329,413697,204801,52563974,483350,124145666,483347,413697,413713,479233,204806,413700,483333,413697,204805,52563974,135172,413700,483333,413697,52563973,135169,344069,409601,475137,65543,135174,413743,344088,409601,135171,135171,123797505,123797539,106041346,123797528,344065,123797536,135171,135171,135169,106041352,344078,413705,135171,135170,413697,27200196617,413704,344065,409601,413729,344079,409601,52494341,27164475432,344100,344093,344078,344065,52494341,52494337,27164475398,344081,344083,413706,52494340,413697,6963268222995,22601072669,413702,344065,409601,413735,344065,52494341,413709,344065,52494341,344095,413697,344065,135174,31727878163,122880026,344099,344103,344069,344065,31727878150,31727878145,344116,344094,31727878154,106041345,106041359,106041365,8131499327504,8131499327489,106041346,106041358,106041361,106041419,31727878147,31727878146,31727878171,8131499327491,8131499327554,31727878188,31727878146,31727878159,31727878145,8131499327491,8131499327524,8131499327491,344104,31727878148,344065,31727878160,31727878152,344138,31727878149,344102,31727878150,31727878155,344084,31727878149,31727878160,344104,135173,135169,344098,106041349,106041367,106041357,106041363,123928595,344136,344088,123928612,344108,344126,344083,344087,344099,413697,135173,413697,31798263832,413698,413719,413707,27200196610,88215586,31798263815,122880004,88215556,413700,413725,413733,413713,413734,413734,413718,413712,344069,409601,135174,413751,344065,135170,135172,413710,344065,135171,135171,344080,413697,344065,483329,65539,65539,483329,135170,135171,483329,8136044969987,483330,344065,31781355525,135170,135170,105971713,88215557,105971716,483329,344065,135172,135169,344065,8140410126337,52494340,483329,135173,483329,2082832076898307,483330,344065,483352,344068,483330,344068,8136062730242,135172,135170,88215558,483381,344065,135173,344065,483365,483331,344068,483330,344068,135174,483357,344073,135170,135172,344071,483329,135172,135170,344072,413697,479233,344065,409601,204801,65542,204801,483366,413697,344065,204805,413720,344065,483329,413697,344065,51511328,413720,344065,204805,413700,344065,204805,344070,413697,344065,483339,413697,344065,65538,204801,65540,51511302,413700,344065,51511308,123797506,344068,413702,344065,483329,413697,344065,135169,200705,34668550,204801,52563974] = 68719476736 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 6000 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((6000 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G644443333

namespace G55443333
def cls : Cls := mkCls 8 [3,3,3,3,4,4,5,5]
def K := ckG cls 2025 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] [483361,204804,483343,483347,204803,204801,483343,483345,483359,204804,123936797,483341,204803,204801,135179,88145921,204803,204801,123936787,483332,483351,88145921,483344,204804,483389,88145921,204803,204801,135178,135169,204803,204801,204808,204801,204801,123867137,204880,204820,204801,204838,204814,204802,204820,204801,483330,135173,483357,483368,483342,135189,135170,483412,135172,135169,123867166,483363,135171,135169,135169,204810,52563973,204828,483331,52563971,135170,204809,52563974,135169,204804,344067,65541,344065,135172,344065,204803,344065,344100,204805,344079,135172,344065,135169,123797505,123797526,123797517,344065,204810,123797519,344065,204803,344065,135174,344095,344120,344081,135171,135170,135203,135170,135169,88215569,88215570,344074,135171,135169,344065,204802,52563973,344081,344066,52563970,135171,204804,344068,204804,344068,52563971,135170,344068,483329,65542,135173,483337,344065,135184,135170,483357,344065,135171,135169,344065,483383,344065,52494339,344065,483346,344078,135173,123867163,88215580,31763599392,483413,344065,135172,344065,344082,344082,483329,344074,135173,344075,483329,135171,135170,344074,65540,65538,135171,135170,135180,135170,135169,123797505,123797511,135177,135169,88145921,135171,135169,31763529729,135176,135169,135169,52494340,135173,52494351,135196,135169,31727878160,31727878159,31727878162,31727878145,31727878166,135175,22601072645,22601072652,135194,135170,8131499327491,8131499327501,8131499327494,8131499327488,8131499327489,8131499327529,8131499327496,8131499327490,135172,135169,135188,135178,135171,135182,135170,135175,135169,483331,344065,65540,65537,344065,135171,135169,344065,52494339,344065,135172,344065,344071,135173,344073,483329,135171,135170,344068,204801,65541,204801,344077,123797516,344070,344086,483329,65539,204801,65538,51511301,51511308,88145922,344068,135169,200705,34668549,204801,52563973] = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 2025 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((2025 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G55443333

namespace G6443333
def cls : Cls := mkCls 7 [3,3,3,3,4,4,6]
def K := ckG cls 585 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] [344100,135173,88215569,344066,204802,52563972,344071,344066,65541,135172,135176,135169,88145921,135194,135193,344071,204802,65540,204801,344073,344066,135169,200705] = 2097152 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 585 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((585 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G6443333

namespace G544444333
def cls : Cls := mkCls 9 [3,3,3,4,4,4,4,4,5]
def K := ckG cls 6776 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [64,130,262,2104,2105,1053,527,33,17,9,5,3] [344082,88354820,344069,483329,88354818,274433,274460,274448,274433,274452,274433,274433,483329,274452,483340,274434,274433,344065,483355,344073,344078,344073,344065,344082,344073,483335,483342,344066,483345,344067,483333,344085,344073,344086,344085,344066,344089,344071,344071,344081,483329,274433,339969,483353,344066,274436,124006429,483341,274434,274433,483329,344071,88354820,483342,344067,483338,88354818,274434,344067,344069,124006401,483329,135174,105971713,123867177,105971721,123867137,274434,274433,274433,105971746,274435,274433,274449,274433,274433,105971725,88215564,105971713,88215565,88215561,88215553,105971713,88215555,88215565,105971719,88215555,31763599408,31763599440,31763599410,31763599368,105971904,105971731,105971802,105971728,105971741,105971753,274438,105971756,274435,274433,105971719,105971729,274440,274433,274433,105971743,105971727,274436,27182301207,274473,274433,27182301189,105971740,274435,274433,105971723,105971738,274435,274433,105971724,274452,274433,274433,105971724,274446,27182301212,274462,274433,27182301186,105971721,274435,274433,274484,274481,274433,274456,274433,274433,274510,274485,274433,274471,274488,274434,274455,274433,105971720,483329,135172,135169,483329,274452,483338,274434,274433,88215554,483329,88215563,88215561,88215569,483329,483370,483351,483348,483341,483404,483345,483350,483484,274433,483354,274439,124006429,483341,274434,274433,483329,483403,274435,483329,483341,483339,274436,483342,483346,274434,274434,124006419,483329,274451,274450,274433,274452,274433,274433,274466,274473,274433,274447,274473,274434,274437,274433,483331,483357,274442,483350,274434,274433,483329,124006427,483378,274435,483329,483342,483330,274436,483343,274434,274434,483332,344065,135173,344065,8140410126337,483329,22618968066,8140410126338,31511871679,31511871533,31511871521,31511871493,31511871500,31511871570,31511871489,483329,344065,8140410126337,135171,344065,135170,344099,344078,344095,344069,123867183,123867158,344065,344090,344069,123867145,123867151,123867138,22618968069,70389762,70389788,70389771,70389761,70389776,70389761,70389761,70389796,70389827,70389761,70389775,70389773,70389762,70389765,70389761,31745773619,31745773592,31745773580,31745773574,31745773570,31745773569,31745773595,31745773631,31745773572,31745773616,31745773569,31745773590,31745773589,31745773570,31745773574,31745773570,31745773570,344065,344087,344075,344065,344086,344069,344219,344085,483371,274433,339969,135172,274433,339969,344088,124006401,344072,344065,344082,483331,274435,483329,483341,483330,274436,483335,274434,274434,483332,344065,88354820,344088,88354820,344069,88354821,274433,344067,344073,344065,88354818,274433,274433,344078,88354820,344074,31745773569,344071,344065,123867137,88354818,274433,274433,344066,344074,88354820,344069,88354825,274433,344067,344066,88354818,274433,274433,274495,274467,274433,274468,274433,274433,274476,274449,274433,274467,274433,274433,274486,274481,274433,274456,274433,274433,344071,344131,344078,344078,344065,344082,344096,344074,344065,344089,344076,344083,344075,344065,344086,344069,274435,339969,483329,135173,483329,344073,88354820,344069,483329,88354818,274433,483368,274439,124006429,483341,274434,274433,483329,274464,274450,274433,274452,274433,274433,483329,344065,483357,344071,344082,344075,344065,344086,344069,483331,483340,483342,483330,274433,339969,135174,483360,483349,483343,274436,483348,274434,274433,483329,274524,274453,274433,274452,274433,274433,483333,483345,483349,483343,88215553,88215567,88215562,88215553,88215576,483335,483350,88215554,483329,483345,88215555,483338,483720,483354,483339,483362,483337,483345,483346,483393,483350,483339,483343,274433,483368,483337,274439,124006423,483346,274434,274433,483329,483339,483403,274435,483329,483345,483348,274436,483342,274434,274434,124006415,483329,135172,135170,274467,274443,274433,274448,274433,274433,123867177,274442,123867158,274434,274433,274433,88215556,88215577,88215561,88215568,88215571,88215563,88215553,88215574,88215557,88215561,31763599421,31763599440,274745,274487,274467,274433,274464,274433,274433,274490,274499,274433,274455,274460,274434,274438,274433,483331,344065,135173,344065,483357,483339,483343,344065,344085,483335,483342,483330,22618968069,483348,483351,483339,70389764,483346,70389762,70389761,483329,31745773596,483374,70389763,483329,483341,483330,70389764,483335,70389762,70389762,483332,344065,274433,339969,413697,479233,65541,413697,479233,135172,413697,479233,413712,479233,6963250462723,483329,483375,413698,479233,274433,2065180029747203,413715,274435,413697,413719,274438,413723,483331,413697,27200126978,483329,135171,88145921,31781425154,106041361,88145923,106041345,106041365,483330,70389763,483329,70389774,483338,88145922,70389764,483341,483330,483330,8136080625666,27182370841,27182370825,27182370817,27182370853,27182370847,27182370831,483334,88145921,483347,483342,483330,483365,88145922,483344,483330,483333,413697,479233,274433,8067109421059,135170,274433,6967597793281,413697,483329,413697,413736,274435,413697,413708,274452,413697,274433,123867175,274439,31745773597,123867149,274434,274433,274433,274464,274450,274433,274452,274433,274433,413697,413755,274435,413697,274444,413697,274433,413719,413708,413783,413715,413732,413707,413739,413719,413740,413736,413722,413982,274433,413748,274435,413697,413707,274450,413697,274433,413720,274450,106180641,274463,274433,106180611,413700,274435,413697,483331,135173,483329,274452,483338,31781425155,106041370,274435,274433,483336,483358,483345,483341,483339,483408,483340,483342,483330,483431,483352,483344,483342,483330,483365,274434,483352,274437,124006421,483330,483366,274437,483340,483330,483330,413697,479233,135174,413722,483329,483337,413700,479233,483353,483339,413703,479233,483341,124145666,483343,413697,413740,413750,413717,413725,413717,483329,413697,27182370853,483329,483337,413700,479233,70389762,413697,479233,483339,413727,413713,483330,70389763,483329,8136080625672,483342,413697,479233,413745,413719,413707,413724,413733,413821,413730,483331,413697,483349,483345,483348,413697,479233,483346,413698,479233,413727,483329,483343,413700,479233,135171,135171,413714,413714,413718,123867155,123867150,123867138,123867151,123867165,413698,70389764,413716,70389763,413697,413723,70389766,413724,31745773603,31745773589,31745773572,31745773581,31745773569,31745773618,31745773592,31745773580,413703,413738,413730,413715,413718,483331,413697,274433,135173,274433,413725,483331,413698,479233,483345,413697,483330,413697,344065,409601,475137,274433,339969,405505,65543,344090,409601,88354819,413697,106250243,413700,106250245,344065,413698,88354818,413697,274433,106250242,344065,344074,409601,88354819,413697,106250243,413705,106250242,344065,88354818,413697,274433,344084,88354820,344074,344078,344065,88354819,274433,344067,344074,344065,88354821,274433,274433,344066,344065,413697,344065,274433,123797525,344070,88354820,344075,31745703937,344072,344065,123797510,88354818,274433,274433,344066,344065,344086,88354820,344074,344078,344065,88354819,274433,344067,344074,344065,88354821,274433,274433,344066,344065,123797505,123797530,123797539,123797513,274439,31745703959,123797522,274434,274433,274433,123797515,344065,274433,344089,88354820,344074,344078,344065,88354819,274433,344067,344074,344065,88354821,274433,274433,344066,344065,344074,88354820,344069,88354825,274433,344067,344075,344065,88354818,274433,274433,344078,88354820,344078,344075,344065,88354819,274433,344067,344066,88354818,274433,274433,274506,274467,274433,274464,274433,274433,344066,274433,413697,413723,106180645,413732,274435,413697,413716,274438,413697,274433,413776,274435,413697,413707,274450,413697,274433,274501,274484,274433,274446,274433,274433,413698,413726,413707,413792,413717,413723,413735,274435,344065,409601,274433,339969,483329,65538,65540,483329,344083,88354820,344078,124006401,344069,344065,483329,88354818,274433,483329,344075,88354820,344069,88354823,274433,344067,483331,483364,274437,124006421,483330,344066,274433,31781355522,105971786,274435,274433,105971723,274450,274433,274433,105971740,274435,274433,274493,274458,274433,105971722,105971732,105971763,105971746,274436,483329,344065,483354,483351,483339,344065,8140410126337,483329,483346,483341,483330,344104,344078,344103,483351,8140410126338,344065,483363,483368,344066,8140410126337,483329,274433,339969,413697,479233,344065,409601,274433,339969,135169,34668551,483353,124145666,344068,409601,475137,88354818,413697,479233,106250242,483329,124145666,413720,344065,409601,88354819,413697,106250243,106250248,344065,413698,88354819,413697,274433,106250242,344065,483330,413697,344065,274433,135174,344083,409601,88354819,413697,106250243,413704,106250243,344065,88354819,413697,274433,123867156,344068,88354820,344079,31745773569,344072,344065,123867138,88354818,274433,274433,413698,344065,274433,483329,413697,344065,274433,34668546,65541,135174,344074,409601,88354819,413697,106250243,344092,88354820,344074,88354828,274433,344067,413703,344065,274433,135174,123797505,123797526,123797533,106041346,123797505,344066,274433,413697,344065,274433,483329,413697,344065,274433] = 68719476736 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 6776 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((6776 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G544444333

namespace G54444333
def cls : Cls := mkCls 8 [3,3,3,4,4,4,4,5]
def K := ckG cls 2112 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] [413735,274440,413730,274434,413697,274456,274443,274433,413697,135173,88145921,88145936,106041345,88145947,70389763,88145929,70389762,70389761,27182370859,27182370824,27182370817,88145967,88145943,88145931,413713,135171,135169,413697,70389772,413697,413712,413712,413719,413707,413731,274433,135172,274433,6967597793281,413697,135170,274433,135170,274444,106041381,106041357,106041346,413697,274527,274461,274446,274433,413698,135172,413697,413717,413711,274433,413724,135174,413714,413718,413726,70389762,413697,413761,413711,413713,413706,135171,135170,106041371,70389763,70389777,27182370862,413737,274433,135172,274433,413712,413704,344065,409601,65540,344065,409601,135171,344065,409601,5790455955459,413697,344066,409601,22618898434,413697,135170,70320129,27200196610,413698,344065,409601,106041380,344079,344097,344081,344086,344121,413697,135172,413697,27200196611,413698,413725,413699,344068,409601,135173,413712,344074,409601,344085,413699,344065,135170,135171,344068,413697,344065,274433,339969,405505,65542,344103,274433,105971744,105971727,274439,274487,344065,344090,344101,344081,274445,339969,413697,65538,65539,413697,413713,274436,27200126978,88145946,413701,274433,413728,413699,6967597793282,274433,344065,409601,274433,339969,135169,34668550,413728,344065,274433,135173,344088,274433,413697,344065,274433,34668546,65540,135173,344068,274433,135173,105971713,274436,344065,274433,413697,344065,274433] = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 2112 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((2112 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G54444333

namespace G74444333
def cls : Cls := mkCls 8 [3,3,3,4,4,4,4,7]
def K := ckG cls 2800 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] [413733,274434,413724,413699,135173,88145921,106041360,88145932,70389763,27182370862,88145924,413699,274434,135172,274433,6967597793281,413697,413698,274483,413700,135174,413712,413698,413724,413699,413701,274433,344068,409601,274434,339969,405505,65542,344086,274433,105971733,274436,344066,274435,339969,413697,344066,409601,274433,339969,135169,34668550,413719,344065,274433,413698,344065,274433,413698,344065,274433] = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 2800 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((2800 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G74444333

namespace G5444333
def cls : Cls := mkCls 7 [3,3,3,4,4,4,5]
def K := ckG cls 657 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] [344087,135178,70320129,88215562,70320130,344079,135170,135169,344065,344096,344079,135172,344084,135170,135170,344068,274433,339969,65539,274433,339969,274457,344067,274434,339969,65541,274457,274449,344065,65538,65538,344065,22618898435,344066,274433,339969,135169,34668549,344074,274433,34668546,65539,274436,344065,274433] = 2097152 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 657 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((657 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G5444333

namespace G65444333
def cls : Cls := mkCls 8 [3,3,3,4,4,4,5,6]
def K := ckG cls 3096 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] [274502,274471,274437,274433,274461,274462,135174,88145921,88145935,88145956,70389763,88145928,70389763,70389761,88146022,88145939,135179,135169,70389782,70389783,135289,135169,135169,70389763,70389761,274476,135172,274433,274449,274456,135202,274433,135170,135174,274433,135169,274540,274461,135176,274490,135197,135169,274456,135176,70389828,135256,135170,70389766,135178,135169,70389764,274438,135172,274433,344068,65541,344065,135172,344065,5790455955466,344084,135172,344065,135169,5790455955459,344085,22618898436,135171,70320129,135193,135170,135169,88215555,344068,135171,135169,344065,344094,344099,344090,344089,344101,135173,135223,135169,88215555,344100,135172,344065,344071,135173,344082,344067,135170,135171,344068,135171,135170,344068,65540,344065,65537,22618898435,70320129,344066,344112,344083,344080,135173,344123,135175,344082,344069,344068,274433,339969,65540,274433,339969,344089,88354819,344093,274435,339969,135173,274439,344068,274435,339969,65542,344109,274433,274490,274457,344065,344088,274437,339969,65539,65539,274451,274453,88145943,274478,274444,65538,65539,65537,88145923,274436,344068,65539,65538,344065,22618898436,344067,274433,339969,135169,34668550,344087,274433,135173,344068,274433,135173,274436,344065,274433,34668546,65540,344068,274433,34668547,65539,274438,344065,274433] = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 3096 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((3096 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G65444333

namespace G6544333
def cls : Cls := mkCls 7 [3,3,3,4,4,5,6]
def K := ckG cls 960 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] [135202,70320129,135183,135169,135201,274440,65540,274433,274452,274436,65543,274445,65541,65538,274440,135171,34668549,274438,274436] = 2097152 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 960 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((960 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G6544333

namespace G444433
def cls : Cls := mkCls 6 [3,3,4,4,4,4]
def K := ckG cls 225 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] [274449,339969,204801,270337,335873,274448,339969,204801,270337] = 32768 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 225 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((225 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G444433

namespace G4444444433
def cls : Cls := mkCls 10 [3,3,4,4,4,4,4,4,4,4]
def K := ckG cls 22720 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [128,258,518,8304,16610,132888,265778,265779,66445,33223,4153,2077,1039,65,33,17,9,5,384,770,24672,24673,12337,6169,3085,1543,193,97,49,25,13,7] [274461,106110977,274438,274433,552965,618497,344065,88354821,344075,344065,552961,618497,88354820,274433,344069,344066,552970,622593,552961,413697,204805,413697,274436,413697,274439,413697,274433,141762561,622608,27200266242,274437,88285199,88285185,274445,274433,36327071748,106180612,36327071758,36327071746,36327071756,36327071746,622601,413697,274436,413697,413707,413718,413705,622604,274435,413697,274433,622607,552971,618497,344065,409601,204804,344065,409601,26930847749,344069,344066,552976,413697,106250244,26930847755,344068,87302146,159588368,344067,344065,10481686552578,413697,106250244,552971,622593,552961,274433,339969,405505,70459396,344065,409601,88354820,413697,106250244,123797538,274439,123797512,274435,274433,274433,622599,344065,88354821,123797510,344067,344065,88354828,274434,344069,344072,10477106167809,344076,344065,622593,123797505,88354819,274433,274433,344067,204806,274437,274443,274433,31727878145,274437,274433,274433,622610,88285208,88285185,274437,8131499327504,8131499327488,8131499327489,274445,274433,622651,274437,274465,274434,622649,274436,274433,622656,274435,274433,274433,622607,123797515,204804,204801,204801,274435,274433,274433,274449,274433,274433,274433,159588353,88285186,88285185,274436,274433,88285188,88285193,8131499327490,123797513,88285187,274435,274433,274433,40890474498,123797514,40890474509,40890474510,123797515,40890474499,274437,123797532,123797531,274435,274434,274516,274434,274433,31745703955,31745703960,123797537,274435,274433,274433,622611,344065,204805,344065,123797515,344067,344065,344083,123797516,344076,344065,344076,344066,344078,344065,344082,344079,344084,622608,123797505,87302152,87302145,344079,622621,123797505,344067,344065,123797539,622593,344068,622613,123797511,204803,344065,204802,87302149,344069,344075,344066,344087,344065,344072,344087,344074,87302163,344068,159588359,344068,8131247669250,159588373,344067,344065,159588380,344068,344078,159588364,87302156,40889491460,8131499327490,31727878165,344067,344065,344078,31727878162,344068,8131499327501,31727878151,87302148,87302147,87302146,40889491478,10477088342038,344067,344065,10477088342066,344068,10477088342048,87302149,87302147,87302145,40889491458,40889491457,344068,8131247669249,344072,2682143526420481,344076,344065,344107,344108,344080,622603,123797505,204803,344065,204801,204801,87302148,87302145,344067,123797517,159727632,123797522,622593,344068,123797512,274433,339969,70459397,344065,88354821,344072,123797513,344068,31763529743,123797508,88354818,274435,159588353,344068,159588376,123797505,88354819,274434,344068,344090,31745703937,123797505,622593,70459395,344065,204802,88354819,274434,344068,344078,622603,88354823,274433,31727878145,123797505,552961,618497,413696,552985,274441,106110977,552964,274451,274433,9239869325313,9239869325313,552975,274434,274433,274433,552961,552986,552970,552989,274437,553019,274435,274433,552961,552985,552982,552982,274437,553051,274434,274434,552961,552995,553005,274436,274433,552984,274434,274433,274434,141832233,552961,413697,9313222459393,552961,204803,413697,204801,552961,274434,413697,274433,552961,553007,413711,413706,552967,2384185003147271,413716,552971,274437,141832207,36093100055,36344967177,36344967178,36093100044,36093100069,36093100033,552961,274435,274433,552961,106180614,552961,2384185003147286,552980,413697,9313222459393,552961,204806,552971,552977,413697,552968,413698,413702,552967,553104,552974,552976,552984,552969,552977,552990,552977,552988,413697,552969,552966,413698,413702,552967,2384184985321474,9239869325343,552964,413697,2384184985321473,413713,413712,413702,413705,413703,413711,413826,413718,413705,552977,204804,204802,36093100052,36093100044,36093100064,36093100036,141762568,141762569,141762577,141762600,141762568,36093100273,36344897544,36344897552,36344897546,36093100039,36093100063,8144652664860,36344897546,36093100033,36093100439,36093100033,552961,204802,204802,204801,552961,552981,552984,552978,552988,552991,552975,106110984,552961,106110988,106110991,552961,552991,552988,552991,106110977,552981,106110979,552965,2384184985321485,9239869325441,9239869325355,9239869325342,9239869325335,9239869325314,552961,413697,9313222459393,552961,274433,70459398,413749,413707,413697,413707,274444,141762561,141762569,413698,141762584,413697,141762568,413698,413697,413707,141762570,274436,274433,413705,413774,413710,413705,413697,413714,413705,274443,9239869325314,9239869325349,9239869325343,9239869325322,9239869325319,274435,274434,106180663,106180615,106180620,274571,274433,106180649,106180627,106180610,106180626,106180622,413775,274436,413697,413719,552971,70459394,204803,552961,274436,552961,2365411163176967,552976,413697,552976,413698,552977,413699,552965,9239869325314,274435,274434,141832231,106180617,106180615,106180630,36344967223,36344967176,9239886102574,9239886102553,552962,413697,274436,413697,2384184985321473,9313222459394,70459394,204802,204802,274435,274434,36093100051,36093100074,36093100057,36093100034,274436,274433,141762561,27182505987,9239887151145,9239887151129,141762562,9239887151106,36093100034,274435,36344897537,36093100033,36093100033,552961,413697,9313222459393,622593,552961,344065,409601,344093,552961,618497,552982,618497,344068,622593,552961,552996,618497,106110977,106110986,552967,622604,552961,622642,622656,622615,622607,552970,618497,344065,344096,622621,344068,622611,344067,344065,622642,344068,622613,344074,552971,618497,553003,344067,552961,552988,344068,344066,552961,610633948483092497,552964,344076,610633948483092488,610633948483092486,610633948483092485,141901825,552971,344068,622593,552961,413697,204805,413697,413711,622640,413697,622601,413723,141762567,141762594,141762582,413697,141762585,622593,27200266242,9248528465921,36327071792,36327071775,36327071745,36327071784,36327071746,36327071747,10343745126417,10343745126410,36327071762,10343745126408,10343745126406,10343745126405,36327071745,36327071759,10343745126405,10343745126405,36327071745,36327071745,36327071758,622593,413697,9248528465921,2684356023877633,552961,618497,344065,409601,686931337004777473,552961,344089,552965,618497,413697,106250244,413702,552967,622593,552961,344083,344071,344065,622603,344091,622621,344068,622611,344067,344065,552970,618497,413697,552973,413698,413702,552967,552998,552975,552988,413697,413706,552970,413724,413705,552977,622593,552961,344065,409601,413715,141901825,622598,622608,413699,552967,618497,344068,552977,622593,552961,413697,106250244,204816,344083,344067,622593,344086,622623,344068,622593,344067,141762575,344076,141762561,344066,141762599,344067,344065,141762588,344068,344066,141762561,622593,106110996,622652,106110977,106110991,622604,622611,106110979,36344897574,36344897546,36344897674,36344897546,36344897549,36344897543,36344897604,622593,2647998788075643,2647998788075542,2647998788075530,2647998788075547,2647998788075521,2647998788075528,2647998788075526,2647998788075525,2647998788075523,2647998788075589,622593,622623,622604,622623,622621,622613,622603,622668,622622,622606,344071,682691542521020420,622593,622620,622608,622603,344074,2085057424588824,622627,344068,622618,344067,344065,686633296001564696,686633296001564683,159727617,686633296001564681,686633296001564692,622599,344068,622612,344071,682691542521020429,552961,618497,413697,2666763837833218,622593,552961,344065,409601,686931337004777473,274433,339969,405505,204801,270337,335873,483329,548865,614401,413697,479233,544769,344065,409601,475137,274433,339969,405505,204801,270337,335873,483352,274439,106110977,483333,274435,274433,483329,483337,622602,344065,88354821,483334,344067,483329,8140410265603,88354825,274434,344069,344065,344076,40926195713,344078,344065,622603,483329,88354819,274433,483329,344067,483329,413706,479233,204804,413697,479233,274435,413697,479233,413706,413705,483329,274434,413697,479233,274433,159588353,27200266242,483329,274436,483329,88285188,483329,88285185,31781564426,88285189,88285185,10477139927042,31763668994,483349,88285187,483329,274441,483329,274433,40890474498,483329,31781564427,106180609,40890474499,106180611,106180623,483329,40890474499,483329,413706,479233,274435,413697,479233,8071421435911,2682083700187141,413705,483329,622593,344065,409601,475137,204803,344065,409601,475137,26930847748,483329,344067,483329,413703,479233,274433,339969,405505,471041,141623324,344066,344065,274437,106110977,141623300,274443,274433,141623320,274434,274433,274433,274433,344079,88354821,344073,344065,344076,344066,344078,344065,141623307,88354818,274434,274433,344067,344073,141623310,344066,344066,141623306,88354820,274433,344069,344066,141623312,88354818,274433,274434,344066,344066,344076,344065,36309106689,141623297,413697,204805,413697,274436,413697,413709,274448,413697,274433,36291280897,413704,36291280903,274445,413697,274433,274433,413713,27200266252,274437,88285191,88285185,88285185,88285193,88285185,88285203,88285186,88285193,88285185,274446,274433,106242052,9299730432002,9299730432001,106180618,9299730432006,9299730432001,9299730432031,9299730432002,9299730432018,9299730432002,9299730432010,274435,274433,274433,106242050,106180621,106180609,106180615,106180623,9304058953773,105193501,9304058953738,413738,274436,413697,413712,413716,413708,274445,413697,274434,413708,413727,413705,274451,413697,274433,413717,413710,141623307,204803,413697,204801,204801,274434,413697,274433,274433,27200266262,88285185,88285185,274435,274433,274433,88285186,88285185,106180610,106180609,88285187,88285198,141623316,88285186,88285186,141623304,413697,274436,413697,413706,141623306,413724,413705,141623313,274434,413697,274434,413714,36309106719,413699,36309106693,141623308,344065,409601,204804,344065,409601,26930847749,344069,344066,141623306,413697,106250244,26930847751,344068,87302146,344075,344066,344078,344065,413706,106250244,141623301,204802,344065,409601,204802,26930847747,87302146,344066,344066,344073,344065,413707,106250244,26930847752,87302146,344066,87302145,36291280907,413697,106250244,141623307,274433,339969,405505,70459396,344065,409601,88354820,413697,106250244,622597,483329,483358,10486034792449,622593,274437,124006419,10412681658385,622601,483329,10486034792449,622593,344065,88354821,483338,344079,622621,483329,344067,483329,2684424960409601,88354819,274434,344068,40674328578,344076,159657996,40674328578,344066,40926195713,40674328577,40674328577,622593,483329,10486034792449,204806,274437,622649,274436,274433,123936769,123936795,622593,274435,274433,274433,10412663832577,10412663832577,622593,88285202,88285191,88285185,622593,88285204,622599,88285188,622616,88285187,88285185,274437,31763668999,31763668998,31763668993,687212794212319233,622601,31763669019,622621,31763668997,31763669005,622603,31763668996,31763668992,31763668993,274445,274433,2665651103662188,2665651103662091,2665651103662090,2665651103662095,2665651103662081,2665651103662082,2665651103662089,2665651103662096,2665651103662081,622593,274437,622637,622632,622609,622613,274441,274434,159658005,622725,274436,274433,159658044,159657995,622668,274435,274433,274433,622608,483336,10486034792449,622593,344065,204805,344065,483343,344074,622618,483329,344067,483329,622603,483351,622593,344068,622616,483329,87302153,344093,344090,344065,344101,687212789934129170,344066,344066,344099,344065,687212794212319234,344099,344099,344090,622612,483329,87302152,483329,622603,344074,10412663832591,10412663832597,622593,483329,2684424942583809,483343,159727632,483347,622593,2684424942583810,483329,204803,344065,204802,87302149,344068,40674328578,344071,40674328592,344066,344066,40674328597,40674328577,344092,10412699484170,40674328597,40674328578,87302148,344068,159588367,344068,31762685954,40890474506,687212794212319240,159588353,687212794212319234,159588394,344068,344078,159588363,40674328581,87302148,87302147,87302146,40674328597,40889491458,40889491468,10477124132871,10412699484162,40926126081,40674328577,40926126154,40674328578,40926126081,40674328577,622593,483329,10486034792449,274433,339969,70459397,344065,88354821,483346,344068,483344,344068,483349,88354818,274435,159588353,344068,2665650852003842,159588369,483329,88354819,274434,10412663832578,10412663832578,483329,622593,10486034792450,483329,413697,479233,344065,409601,274433,339969,204801,270337,552961,618497,483329,548865,413697,479233,344065,409601,274433,339969,204801,270337] = 35184372088832 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 22720 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((22720 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G4444444433

namespace G64444433
def cls : Cls := mkCls 8 [3,3,4,4,4,4,4,6]
def K := ckG cls 3256 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] [274457,70459396,274446,106110977,274437,274433,413697,70459394,204801,413697,88145991,204803,204801,88145931,204818,204801,204801,413698,413730,204805,106110997,413698,274434,413716,413719,413707,274433,6967597793281,413697,413714,413709,413698,274472,274446,274471,413719,204801,270337,413729,204805,106110993,413698,274434,70459396,413703,413698,344065,409601,65540,344065,409601,22618898435,413697,344066,409601,204801,6894297088003,413698,344065,274433,339969,405505,204801,270337,335873,274462,339969,70459395,344065,88354819,344072,88354819,274433,70459395,344065,204801,105971732,274436,70459396,274447,27164475393,274440,274433,105971714,70459394,204801,204801,274450,70459396,274442,70459404,204801,274435,344071,344130,204803,344065,274441,339969,204801,270337,413697,65541,413697,27200126979,413698,274433,204804,270337,344065,409601,274433,339969,204801,270337] = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 3256 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((3256 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G64444433

namespace G55444433
def cls : Cls := mkCls 8 [3,3,4,4,4,4,5,5]
def K := ckG cls 3480 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] [274462,70459396,483343,274435,483337,70459395,204801,274435,274434,483329,483349,483364,483347,88145921,204803,204801,123936787,483332,204866,204849,204801,204808,204801,204801,483335,274433,274507,274452,274440,274433,274454,274453,274474,274437,274433,274447,274438,483330,483357,483338,274433,483349,274435,483332,483340,274435,274452,483337,204801,270337,483364,274435,483332,204804,483349,204803,204801,483335,274433,70459396,483335,70459395,204801,344066,65541,344065,344107,204803,344065,123797548,123797514,344065,204803,344065,123797509,22618898434,70320161,70320149,70320162,31745703993,31745703965,31745703941,31745703965,31745703968,344065,344080,344101,344077,204802,344108,204803,344065,344093,204805,22349414403,5794785460228,344068,88285220,344091,204803,344065,204808,344065,204801,344099,2081672738701315,204806,8131247669251,2081672738701316,204806,204801,88285187,344068,204803,344065,204836,204820,204801,204840,204810,344070,483329,274433,339969,65540,274433,339969,344082,274434,339969,18037669892,344065,344089,344086,344068,274434,339969,204801,270337,335873,483361,274433,339969,70459395,344065,88354819,88354824,274433,123936769,483329,274460,70459396,274448,274440,274433,70459401,204801,274435,70459397,204801,204801,274434,274433,483330,344065,483347,483363,483341,344065,204803,344065,483335,274433,339969,204801,270337,65542,274448,70459396,274449,70459398,204801,274435,274450,70459396,123797521,274435,123797508,70459395,204801,274435,123797505,88145979,204803,204801,31763529823,204803,204801,31763529735,204847,204820,204801,274435,274472,274449,204830,270337,483329,344065,65541,344065,344099,22618898436,70320153,344089,204801,344096,344084,344068,274434,339969,204801,270337] = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 3480 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((3480 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G55444433

namespace G6444433
def cls : Cls := mkCls 7 [3,3,4,4,4,4,6]
def K := ckG cls 1024 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] [344104,204802,344091,344067,274433,339969,204802,270337,335873,274466,204803,270337,344065,274434,339969,204801,270337] = 2097152 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 1024 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1024 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G6444433

namespace G65544433
def cls : Cls := mkCls 8 [3,3,4,4,4,5,5,6]
def K := ckG cls 5088 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] [413726,274436,70459396,274447,106110977,274440,274433,413698,70459394,204801,413697,204894,204817,204801,204823,204801,204801,413698,413716,413725,204805,106110993,413698,274434,413716,413713,413706,274433,274449,413703,413710,413704,274474,274468,413709,204801,270337,413728,204805,413703,274434,70459396,413700,65542,204848,204808,204802,105971747,105971729,105971722,204804,105971719,204802,204801,204801,204857,204808,204801,70320171,70320145,27182301269,27182301213,205188,204843,204807,204802,204822,204808,204832,204876,204809,204801,204826,204811,204835,413715,65540,65537,413697,70320131,413697,413718,413701,413714,413704,413710,413699,204801,413729,204805,413703,413717,204805,413700,413698,274436,65541,274433,274449,274456,413705,18037669890,52494364,413763,274433,274450,65541,274433,65538,18037669893,52494338,274436,413700,204801,270337,65540,204801,270337,274466,70459396,274445,70459395,204802,105971732,274439,70459396,274445,105971714,70459394,204801,204801,274456,70459396,70459407,204801,274435,204861,204807,204802,204842,204871,204809,204801,274436,274459,204811,270337,413697,65541,413697,413718,413724,204805,413703,413699,274433,204804,270337,65542,204837,204840,413701,70320154,413759,204831,65572,65538,70320134,204807,413701,274433,65541,274433,18037669893,274436,204801,270337] = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 5088 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((5088 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G65544433

namespace G6544443
def cls : Cls := mkCls 7 [3,4,4,4,4,5,6]
def K := ckG cls 1648 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] [204828,52563972,204814,52563974,135169,274436,274474,204804,270337,135171,200705,266241] = 2097152 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 1648 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1648 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G6544443

theorem grp1 : SBH [(44444333333, 21952)] :=
  sbh_cons (d := [3,3,3,3,3,3,4,4,4,4,4]) (s := 21952) (n := 44444333333)
    (fun V _ _ w A g hw hs hg hd => @G44444333333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_nil)
theorem grp2 : SBH [(43333333333, 6020), (433333333, 1200), (44433333333, 11760), (633333333, 1728), (5443333333, 6552), (543333333, 2016), (53333333, 640), (4333333, 231), (44333333, 720), (444333333, 2223), (55333333, 1080), (544433333, 3765), (54433333, 1215), (74433333, 1568), (65433333, 1782), (44443333, 1280), (444443333, 4032), (644443333, 6000), (55443333, 2025), (6443333, 585), (544444333, 6776), (54444333, 2112), (74444333, 2800), (5444333, 657), (65444333, 3096), (6544333, 960), (444433, 225), (4444444433, 22720), (64444433, 3256), (55444433, 3480), (6444433, 1024), (65544433, 5088), (6544443, 1648)] :=
  sbh_cons (d := [3,3,3,3,3,3,3,3,3,3,4]) (s := 6020) (n := 43333333333)
    (fun V _ _ w A g hw hs hg hd => @G43333333333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,3,3,3,4]) (s := 1200) (n := 433333333)
    (fun V _ _ w A g hw hs hg hd => @G433333333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,3,3,3,4,4,4]) (s := 11760) (n := 44433333333)
    (fun V _ _ w A g hw hs hg hd => @G44433333333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,3,3,3,6]) (s := 1728) (n := 633333333)
    (fun V _ _ w A g hw hs hg hd => @G633333333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,3,3,4,4,5]) (s := 6552) (n := 5443333333)
    (fun V _ _ w A g hw hs hg hd => @G5443333333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,3,3,4,5]) (s := 2016) (n := 543333333)
    (fun V _ _ w A g hw hs hg hd => @G543333333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,3,3,5]) (s := 640) (n := 53333333)
    (fun V _ _ w A g hw hs hg hd => @G53333333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,3,4]) (s := 231) (n := 4333333)
    (fun V _ _ w A g hw hs hg hd => @G4333333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,3,4,4]) (s := 720) (n := 44333333)
    (fun V _ _ w A g hw hs hg hd => @G44333333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,3,4,4,4]) (s := 2223) (n := 444333333)
    (fun V _ _ w A g hw hs hg hd => @G444333333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,3,5,5]) (s := 1080) (n := 55333333)
    (fun V _ _ w A g hw hs hg hd => @G55333333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,4,4,4,5]) (s := 3765) (n := 544433333)
    (fun V _ _ w A g hw hs hg hd => @G544433333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,4,4,5]) (s := 1215) (n := 54433333)
    (fun V _ _ w A g hw hs hg hd => @G54433333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,4,4,7]) (s := 1568) (n := 74433333)
    (fun V _ _ w A g hw hs hg hd => @G74433333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,4,5,6]) (s := 1782) (n := 65433333)
    (fun V _ _ w A g hw hs hg hd => @G65433333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,4,4,4,4]) (s := 1280) (n := 44443333)
    (fun V _ _ w A g hw hs hg hd => @G44443333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,4,4,4,4,4]) (s := 4032) (n := 444443333)
    (fun V _ _ w A g hw hs hg hd => @G444443333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,4,4,4,4,6]) (s := 6000) (n := 644443333)
    (fun V _ _ w A g hw hs hg hd => @G644443333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,4,4,5,5]) (s := 2025) (n := 55443333)
    (fun V _ _ w A g hw hs hg hd => @G55443333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,4,4,6]) (s := 585) (n := 6443333)
    (fun V _ _ w A g hw hs hg hd => @G6443333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,4,4,4,4,4,5]) (s := 6776) (n := 544444333)
    (fun V _ _ w A g hw hs hg hd => @G544444333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,4,4,4,4,5]) (s := 2112) (n := 54444333)
    (fun V _ _ w A g hw hs hg hd => @G54444333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,4,4,4,4,7]) (s := 2800) (n := 74444333)
    (fun V _ _ w A g hw hs hg hd => @G74444333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,4,4,4,5]) (s := 657) (n := 5444333)
    (fun V _ _ w A g hw hs hg hd => @G5444333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,4,4,4,5,6]) (s := 3096) (n := 65444333)
    (fun V _ _ w A g hw hs hg hd => @G65444333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,4,4,5,6]) (s := 960) (n := 6544333)
    (fun V _ _ w A g hw hs hg hd => @G6544333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,4,4,4,4]) (s := 225) (n := 444433)
    (fun V _ _ w A g hw hs hg hd => @G444433.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,4,4,4,4,4,4,4,4]) (s := 22720) (n := 4444444433)
    (fun V _ _ w A g hw hs hg hd => @G4444444433.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,4,4,4,4,4,6]) (s := 3256) (n := 64444433)
    (fun V _ _ w A g hw hs hg hd => @G64444433.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,4,4,4,4,5,5]) (s := 3480) (n := 55444433)
    (fun V _ _ w A g hw hs hg hd => @G55444433.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,4,4,4,4,6]) (s := 1024) (n := 6444433)
    (fun V _ _ w A g hw hs hg hd => @G6444433.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,4,4,4,5,5,6]) (s := 5088) (n := 65544433)
    (fun V _ _ w A g hw hs hg hd => @G65544433.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,4,4,4,4,5,6]) (s := 1648) (n := 6544443)
    (fun V _ _ w A g hw hs hg hd => @G6544443.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_nil)))))))))))))))))))))))))))))))))
theorem grp : SBH ([(44444333333, 21952)] ++ [(43333333333, 6020), (433333333, 1200), (44433333333, 11760), (633333333, 1728), (5443333333, 6552), (543333333, 2016), (53333333, 640), (4333333, 231), (44333333, 720), (444333333, 2223), (55333333, 1080), (544433333, 3765), (54433333, 1215), (74433333, 1568), (65433333, 1782), (44443333, 1280), (444443333, 4032), (644443333, 6000), (55443333, 2025), (6443333, 585), (544444333, 6776), (54444333, 2112), (74444333, 2800), (5444333, 657), (65444333, 3096), (6544333, 960), (444433, 225), (4444444433, 22720), (64444433, 3256), (55444433, 3480), (6444433, 1024), (65544433, 5088), (6544443, 1648)]) := SBH.append grp1 grp2
end Enum
end A340708F

theorem OMA.solution : OMA.R_oeis_a340708_R2.H2 := A340708F.Enum.grp
