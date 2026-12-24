import OMAStatements.S_mse_4423841

open OMA.S_mse_4423841

/-!
Counterexample on 43 vertices.  Two poles `0, 1` have the nine common neighbours `2, ..., 10`,
and eight of the nine regions between consecutive common neighbours contain an inner square
joined corner to corner.  There are 41 faces and 35 further four-cycles through both poles.
-/

namespace OMA.Aux

open SimpleGraph

/-- Counterclockwise lists of neighbours. -/
def T : List (List ℕ) :=
  [[2, 11, 3, 15, 4, 19, 5, 23, 6, 27, 7, 31, 8, 35, 9, 39, 10],
   [10, 41, 9, 37, 8, 33, 7, 29, 6, 25, 5, 21, 4, 17, 3, 13, 2],
   [14, 0, 1], [18, 0, 12, 1], [22, 0, 16, 1], [26, 0, 20, 1], [30, 0, 24, 1],
   [34, 0, 28, 1], [38, 0, 32, 1], [42, 0, 36, 1], [0, 40, 1],
   [12, 0, 14], [3, 11, 13], [12, 14, 1], [11, 2, 13],
   [16, 0, 18], [4, 15, 17], [16, 18, 1], [15, 3, 17],
   [20, 0, 22], [5, 19, 21], [20, 22, 1], [19, 4, 21],
   [24, 0, 26], [6, 23, 25], [24, 26, 1], [23, 5, 25],
   [28, 0, 30], [7, 27, 29], [28, 30, 1], [27, 6, 29],
   [32, 0, 34], [8, 31, 33], [32, 34, 1], [31, 7, 33],
   [36, 0, 38], [9, 35, 37], [36, 38, 1], [35, 8, 37],
   [40, 0, 42], [10, 39, 41], [40, 42, 1], [39, 9, 41]]

def rot (v : ℕ) : List ℕ := T.getD v []

def adjB (v w : Fin 43) : Bool := (rot v.val).contains w.val

def nx (v w : Fin 43) : Fin 43 :=
  Fin.ofNat 43 ((rot v.val).getD (((rot v.val).idxOf w.val + 1) % (rot v.val).length) 0)

def pv (v w : Fin 43) : Fin 43 :=
  Fin.ofNat 43 ((rot v.val).getD
    (((rot v.val).idxOf w.val + ((rot v.val).length - 1)) % (rot v.val).length) 0)

def hd (v : Fin 43) : Fin 43 := Fin.ofNat 43 ((rot v.val).getD 0 0)

theorem adjB_symm : ∀ v w, adjB v w = true → adjB w v = true := by decide +kernel
theorem adjB_irrefl : ∀ v, ¬ adjB v v = true := by decide +kernel
theorem adjB_nx : ∀ v w, adjB v w = true → adjB v (nx v w) = true := by decide +kernel
theorem adjB_pv : ∀ v w, adjB v w = true → adjB v (pv v w) = true := by decide +kernel
theorem pv_nx : ∀ v w, adjB v w = true → pv v (nx v w) = w := by decide +kernel
theorem nx_pv : ∀ v w, adjB v w = true → nx v (pv v w) = w := by decide +kernel
theorem adjB_hd : ∀ v, adjB v (hd v) = true := by decide +kernel
theorem nx_iter : ∀ v w, adjB v w = true →
    (nx v)^[(rot v.val).idxOf w.val] (hd v) = w := by decide +kernel

def G : SimpleGraph (Fin 43) where
  Adj v w := adjB v w = true
  symm := ⟨fun v w h => adjB_symm v w h⟩
  loopless := ⟨fun v h => adjB_irrefl v h⟩

def sigma : Equiv.Perm G.Dart where
  toFun d := ⟨(d.fst, nx d.fst d.snd), adjB_nx _ _ d.adj⟩
  invFun d := ⟨(d.fst, pv d.fst d.snd), adjB_pv _ _ d.adj⟩
  left_inv d := by
    apply Dart.ext
    exact Prod.ext rfl (pv_nx _ _ d.adj)
  right_inv d := by
    apply Dart.ext
    exact Prod.ext rfl (nx_pv _ _ d.adj)

theorem sigma_iter (v : Fin 43) (w : Fin 43) (h : adjB v w = true) (k : ℕ) :
    ((sigma ^ k) ⟨(v, w), h⟩).toProd = (v, (nx v)^[k] w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply']
    show (((sigma ^ k) ⟨(v, w), h⟩).toProd.1,
      nx ((sigma ^ k) ⟨(v, w), h⟩).toProd.1 ((sigma ^ k) ⟨(v, w), h⟩).toProd.2) = _
    rw [ih]

theorem sigma_hd (d : G.Dart) : sigma.SameCycle ⟨(d.fst, hd d.fst), adjB_hd d.fst⟩ d := by
  refine ⟨((rot d.fst.val).idxOf d.snd.val : ℕ), ?_⟩
  rw [zpow_natCast]
  apply Dart.ext
  rw [sigma_iter, nx_iter _ _ d.adj]

def R : RotationSystem G where
  next := sigma
  fst_next _ := rfl
  sameCycle_next d e h := by
    have h1 := sigma_hd d
    have h2 := sigma_hd e
    have h3 : (⟨(d.fst, hd d.fst), adjB_hd d.fst⟩ : G.Dart) =
        ⟨(e.fst, hd e.fst), adjB_hd e.fst⟩ := by
      apply Dart.ext
      show (d.fst, hd d.fst) = (e.fst, hd e.fst)
      rw [h]
    rw [h3] at h1
    exact h1.symm.trans h2

/-! ### Faces -/

def fs (p : Fin 43 × Fin 43) : Fin 43 × Fin 43 := (p.2, nx p.2 p.1)

theorem face_toProd (d : G.Dart) : (R.faceStep d).toProd = fs d.toProd := rfl

theorem face_iter (d : G.Dart) (k : ℕ) : ((R.faceStep)^[k] d).toProd = fs^[k] d.toProd := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', face_toProd, ih]

theorem fs_four : ∀ v w, adjB v w = true → fs^[4] (v, w) = (v, w) := by decide +kernel
theorem fs_two : ∀ v w, adjB v w = true → fs^[2] (v, w) ≠ (v, w) := by decide +kernel

theorem period (d : G.Dart) : Function.minimalPeriod R.faceStep d = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := Function.minimalPeriod_eq_prime_pow (f := R.faceStep) (x := d) (p := 2) (k := 1)
    (by
      intro h
      apply fs_two _ _ d.adj
      have := congrArg Dart.toProd h
      rw [face_iter] at this
      exact this)
    (by
      apply Dart.ext
      rw [face_iter]
      exact fs_four _ _ d.adj)
  simpa using h

def code (p : Fin 43 × Fin 43) : ℕ := 43 * p.1.val + p.2.val

def better (p q : Fin 43 × Fin 43) : Fin 43 × Fin 43 := if code p ≤ code q then p else q

/-- A canonical dart in the face orbit. -/
def rep (p : Fin 43 × Fin 43) : Fin 43 × Fin 43 :=
  better (better p (fs p)) (better (fs (fs p)) (fs (fs (fs p))))

theorem rep_fs : ∀ v w, adjB v w = true → rep (fs (v, w)) = rep (v, w) := by decide +kernel
theorem rep_mem : ∀ v w, adjB v w = true →
    ∃ k : Fin 4, fs^[k.val] (v, w) = rep (v, w) := by decide +kernel
theorem rep_adj : ∀ v w, adjB v w = true →
    adjB (rep (v, w)).1 (rep (v, w)).2 = true := by decide +kernel
theorem rep_rep : ∀ v w, adjB v w = true → rep (rep (v, w)) = rep (v, w) := by decide +kernel

theorem rep_sameCycle (d e : G.Dart) (h : R.faceStep.SameCycle d e) :
    rep d.toProd = rep e.toProd := by
  have key : ∀ (k : ℕ) (d : G.Dart), rep (((R.faceStep) ^ k) d).toProd = rep d.toProd := by
    intro k
    induction k with
    | zero => intro d; rfl
    | succ k ih =>
      intro d
      rw [pow_succ', Equiv.Perm.mul_apply, face_toProd]
      exact (rep_fs _ _ ((R.faceStep ^ k) d).adj).trans (ih d)
  obtain ⟨n, hn⟩ := h
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [← hn, zpow_natCast, key]
  · have : d = (R.faceStep ^ k) e := by
      rw [← hn, zpow_neg, zpow_natCast]
      exact (Equiv.apply_symm_apply (R.faceStep ^ k) d).symm
    rw [this, key]

theorem sameCycle_rep (d : G.Dart) :
    R.faceStep.SameCycle d ⟨rep d.toProd, rep_adj _ _ d.adj⟩ := by
  obtain ⟨k, hk⟩ := rep_mem _ _ d.adj
  refine ⟨(k.val : ℕ), ?_⟩
  rw [zpow_natCast]
  apply Dart.ext
  have h := face_iter d k.val
  rw [Equiv.Perm.iterate_eq_pow] at h
  exact h.trans hk

abbrev Reps := {p : Fin 43 × Fin 43 // adjB p.1 p.2 = true ∧ rep p = p}

def faceEquiv : R.Face ≃ Reps where
  toFun := Quotient.lift (fun d : G.Dart =>
    (⟨rep d.toProd, rep_adj _ _ d.adj, rep_rep _ _ d.adj⟩ : Reps))
    (fun d e h => Subtype.ext (rep_sameCycle d e h))
  invFun p := Quotient.mk _ (⟨p.1, p.2.1⟩ : G.Dart)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | h d => exact Quotient.sound (sameCycle_rep d).symm
  right_inv p := Subtype.ext p.2.2

theorem card_faces : Nat.card R.Face = 41 := by
  rw [Nat.card_congr faceEquiv, Nat.card_eq_fintype_card]
  decide +kernel

def dartEquiv : G.Dart ≃ {p : Fin 43 × Fin 43 // adjB p.1 p.2 = true} where
  toFun d := ⟨d.toProd, d.adj⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_edges : Nat.card G.edgeSet = 82 := by
  classical
  have h := G.dart_card_eq_twice_card_edges
  have h2 : Fintype.card G.Dart = 164 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr dartEquiv, Nat.card_eq_fintype_card]
    decide +kernel
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
  omega

theorem plane : R.IsPlane := by
  unfold RotationSystem.IsPlane
  rw [card_faces, card_edges, Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num

/-! ### Connectivity -/

/-- Neighbourhoods as bit masks. -/
def M : List ℕ :=
  [0x8888888FFC, 0x222222227FC,
   0x4003, 0x41003, 0x410003, 0x4100003, 0x41000003, 0x410000003, 0x4100000003, 0x41000000003,
   0x10000000003,
   0x5001, 0x2808, 0x5002, 0x2804,
   0x50001, 0x28010, 0x50002, 0x28008,
   0x500001, 0x280020, 0x500002, 0x280010,
   0x5000001, 0x2800040, 0x5000002, 0x2800020,
   0x50000001, 0x28000080, 0x50000002, 0x28000040,
   0x500000001, 0x280000100, 0x500000002, 0x280000080,
   0x5000000001, 0x2800000200, 0x5000000002, 0x2800000100,
   0x50000000001, 0x28000000400, 0x50000000002, 0x28000000200]

theorem M_spec : ∀ v w : Fin 43, (M.getD v.val 0).testBit w.val = adjB v w := by decide +kernel

/-- One pass through the list of masks (the first one having index `i`): whenever the index is
a bit of the current set `m`, its mask, cut down to `A`, is added to `m`. -/
def sweep (A : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, m => m
  | N :: t, i, m => sweep A t (i + 1) (if m.testBit i then m ||| (N &&& A) else m)

def bfs : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, A, m => if m == A then true else bfs n A (sweep A M 0 m)

theorem sweep_sound (P : ℕ → Prop) (A : ℕ)
    (hP : ∀ i w, P i → (M.getD i 0).testBit w = true → A.testBit w = true → P w)
    (L : List ℕ) : ∀ (i m : ℕ), (∀ j, L.getD j 0 = M.getD (i + j) 0 ∨ L.length ≤ j) →
      (∀ w, m.testBit w = true → P w) → ∀ w, (sweep A L i m).testBit w = true → P w := by
  induction L with
  | nil => intro i m _ hm w h; exact hm w h
  | cons N t ih =>
    intro i m hL hm
    refine ih (i + 1) _ ?_ ?_
    · intro j
      rcases hL (j + 1) with h | h
      · left
        rw [List.getD_cons_succ] at h
        rw [h]
        congr 1
        omega
      · right
        simpa using h
    · intro w hw
      split_ifs at hw with h0
      · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true] at hw
        rcases hw with hw | hw
        · exact hm w hw
        · refine hP i w (hm i h0) ?_ hw.2
          rcases hL 0 with h | h
          · rw [Nat.add_zero, List.getD_cons_zero] at h
            rw [← h]
            exact hw.1
          · simp at h
      · exact hm w hw

theorem bfs_sound (P : ℕ → Prop) (A : ℕ)
    (hP : ∀ i w, P i → (M.getD i 0).testBit w = true → A.testBit w = true → P w) :
    ∀ (n m : ℕ), (∀ w, m.testBit w = true → P w) → bfs n A m = true →
      ∀ w, A.testBit w = true → P w := by
  intro n
  induction n with
  | zero => intro m _ h; exact absurd h (by simp [bfs])
  | succ n ih =>
    intro m hm h
    unfold bfs at h
    split_ifs at h with h0
    · have : m = A := by simpa using h0
      rw [← this]; exact hm
    · exact ih _ (sweep_sound P A hP M 0 m (fun j => Or.inl (by rw [Nat.zero_add])) hm) h

/-- If the search from `r` inside the mask `A` reaches all of `A`, the graph with the vertices
outside `A` deleted is connected. -/
theorem connected_of_bfs (S : Finset (Fin 43)) (A n : ℕ) (r : Fin 43)
    (hA : ∀ w : ℕ, A.testBit w = true ↔ ∃ h : w < 43, (⟨w, h⟩ : Fin 43) ∉ S)
    (hr : r ∉ S) (h : bfs n A (2 ^ r.val) = true) :
    (G.induce {v | v ∉ S}).Connected := by
  have key := bfs_sound
    (fun w => ∃ h : w < 43, ∃ hS : (⟨w, h⟩ : Fin 43) ∉ S,
      (G.induce {v | v ∉ S}).Reachable ⟨r, hr⟩ ⟨⟨w, h⟩, hS⟩) A
    (by
      rintro i w ⟨hi, hiS, hreach⟩ hw hAw
      obtain ⟨hw43, hwS⟩ := (hA w).1 hAw
      refine ⟨hw43, hwS, hreach.trans (Adj.reachable ?_)⟩
      show adjB ⟨i, hi⟩ ⟨w, hw43⟩ = true
      rw [← M_spec]
      exact hw)
    n (2 ^ r.val)
    (by
      intro w hw
      rw [Nat.testBit_two_pow] at hw
      have : r.val = w := by simpa using hw
      subst this
      exact ⟨r.isLt, hr, Reachable.refl _⟩) h
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨r, hr⟩, ?_⟩
  rintro ⟨w, hw⟩
  obtain ⟨_, _, h⟩ := key w.val ((hA w.val).2 ⟨w.isLt, hw⟩)
  exact h

def full : ℕ := 0x7FFFFFFFFFF

def mask (a b : Fin 43) : ℕ := full ^^^ (2 ^ a.val ||| 2 ^ b.val)

def root (a b : Fin 43) : Fin 43 :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 6

theorem bfs_full : bfs 40 full (2 ^ (0 : Fin 43).val) = true := by decide +kernel
theorem bfs_pair : ∀ a b : Fin 43, a.val ≤ b.val →
    bfs 40 (mask a b) (2 ^ (root a b).val) = true := by
  decide +kernel
theorem root_ne : ∀ a b : Fin 43, root a b ≠ a ∧ root a b ≠ b := by decide +kernel

theorem full_testBit (w : ℕ) : full.testBit w = decide (w < 43) := by
  have : full = 2 ^ 43 - 1 := by norm_num [full]
  rw [this, Nat.testBit_two_pow_sub_one]

theorem mask_testBit (a b : Fin 43) (w : ℕ) :
    (mask a b).testBit w = true ↔ ∃ h : w < 43, (⟨w, h⟩ : Fin 43) ∉ ({a, b} : Finset (Fin 43)) := by
  unfold mask
  rw [Nat.testBit_xor, full_testBit, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
  have ha := a.isLt
  have hb := b.isLt
  by_cases hw : w < 43
  · have e1 : w = a.val ↔ a.val = w := eq_comm
    have e2 : w = b.val ↔ b.val = w := eq_comm
    simp only [hw, exists_true_left, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, e1, e2]
    by_cases h1 : a.val = w <;> by_cases h2 : b.val = w <;> simp [h1, h2]
  · have h1 : a.val ≠ w := by omega
    have h2 : b.val ≠ w := by omega
    simp [hw, h1, h2]

theorem connected_pair (a b : Fin 43) :
    (G.induce {v | v ∉ ({a, b} : Finset (Fin 43))}).Connected := by
  have key : ∀ a b : Fin 43, a.val ≤ b.val →
      (G.induce {v | v ∉ ({a, b} : Finset (Fin 43))}).Connected := fun a b hab =>
    connected_of_bfs {a, b} (mask a b) 40 (root a b) (mask_testBit a b)
      (by have := root_ne a b; simp [this.1, this.2]) (bfs_pair a b hab)
  rcases le_total a.val b.val with hab | hab
  · exact key a b hab
  · rw [Finset.pair_comm]
    exact key b a hab

theorem connected_empty :
    (G.induce {v | v ∉ (∅ : Finset (Fin 43))}).Connected :=
  connected_of_bfs ∅ full 40 0 (by intro w; rw [full_testBit]; simp) (by simp) bfs_full

theorem three_connected : IsVertexConnected 3 G := by
  refine ⟨by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; norm_num, ?_⟩
  intro S hS
  have h : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases h with h | h | h
  · rw [Finset.card_eq_zero] at h
    subst h
    exact connected_empty
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
    have := connected_pair a a
    rwa [Finset.pair_eq_singleton] at this
  · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.1 h
    exact connected_pair a b

theorem connected : G.Connected := by
  refine connected_empty.map (Embedding.induce _).toHom ?_
  intro v
  exact ⟨⟨v, by simp⟩, rfl⟩

/-! ### Four-cycles -/

def Q : List (List ℕ) :=
  ((List.range 8).flatMap fun i =>
    [[0, 2 + i, 14 + 4 * i, 11 + 4 * i], [0, 11 + 4 * i, 12 + 4 * i, 3 + i],
     [3 + i, 12 + 4 * i, 13 + 4 * i, 1], [1, 13 + 4 * i, 14 + 4 * i, 2 + i],
     [11 + 4 * i, 12 + 4 * i, 13 + 4 * i, 14 + 4 * i]]) ++
  ((List.range 9).flatMap fun j => (List.range j).map fun i => [0, 2 + i, 1, 2 + j])

def cyc (i : Fin 76) (k : Fin 4) : Fin 43 := Fin.ofNat 43 ((Q.getD i.val []).getD k.val 0)

theorem cyc_adj : ∀ i k, adjB (cyc i k) (cyc i (k + 1)) = true := by decide +kernel
theorem cyc_inj : ∀ i k l, cyc i k = cyc i l → k = l := by decide +kernel

/-- The vertex set of a listed cycle, as a bit mask. -/
def cm (i : Fin 76) : ℕ := (Finset.univ.image (cyc i)).sum fun v => 2 ^ v.val

theorem cm_nodup : ((List.finRange 76).map cm).Nodup := by decide +kernel

theorem cyc_sep (i j : Fin 76) (h : Set.range (cyc i) = Set.range (cyc j)) : i = j := by
  have h1 : Finset.univ.image (cyc i) = Finset.univ.image (cyc j) := by
    apply Finset.coe_injective
    simpa using h
  have h2 : cm i = cm j := by unfold cm; rw [h1]
  exact List.inj_on_of_nodup_map cm_nodup (List.mem_finRange i) (List.mem_finRange j) h2

def cycCopy (i : Fin 76) : Copy (cycleGraph 4) G where
  toHom :=
    { toFun := cyc i
      map_rel' := by
        intro k l h
        rw [cycleGraph_adj] at h
        show adjB (cyc i k) (cyc i l) = true
        rcases h with h | h
        · have : k = l + 1 := by rw [← h]; abel
          rw [this]
          exact adjB_symm _ _ (cyc_adj i l)
        · have : l = k + 1 := by rw [← h]; abel
          rw [this]
          exact cyc_adj i k }
  injective' := fun k l h => cyc_inj i k l h

theorem cycCopy_inj : Function.Injective fun i => (cycCopy i).toSubgraph := by
  intro i j h
  have hv : ∀ i, (cycCopy i).toSubgraph.verts = Set.range (cyc i) := fun i => Set.image_univ
  apply cyc_sep
  rw [← hv, ← hv]
  exact congrArg Subgraph.verts h

/-- A family of copies with pairwise distinct images bounds the number of copies from below. -/
theorem le_copyCount {V W ι : Type*} [Fintype V] [Fintype ι] (K : SimpleGraph V)
    (H : SimpleGraph W) (f : ι → Copy H K) (hf : Function.Injective fun i => (f i).toSubgraph) :
    Fintype.card ι ≤ K.copyCount H := by
  classical
  rw [← Finset.card_univ, ← Finset.card_image_of_injective _ hf, copyCount]
  apply Finset.card_le_card
  intro H' hH
  rw [Finset.mem_image] at hH
  obtain ⟨i, -, hi⟩ := hH
  rw [Finset.mem_filter, ← hi]
  exact ⟨Finset.mem_univ _, ⟨(f i).isoToSubgraph⟩⟩

theorem count : 76 ≤ G.copyCount (cycleGraph 4) := by
  have h := le_copyCount G (cycleGraph 4) cycCopy cycCopy_inj
  rwa [Fintype.card_fin] at h

end OMA.Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_4423841.main) := by
  rintro ⟨_, _, h⟩
  have h43 := (h 43 (by norm_num)).2
    ⟨OMA.Aux.G, ⟨OMA.Aux.connected, OMA.Aux.R, OMA.Aux.plane, OMA.Aux.period⟩,
      OMA.Aux.three_connected, rfl⟩
  have := OMA.Aux.count
  omega
