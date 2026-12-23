import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.R1`

Clean 3-way modular split of `H2.R1.H3` (`r_o = 1, L_1 >= 13`) keeping every file well under `512 KiB`:
- `H1`: Asymmetric DFLY bipartite block edge+cross bound against `C_13` (`14 <= |B| <= 20`).
- `H2`: Block-cut DP edge bounds & 4-way structural decomposition (`BlockCut + Kopylov + Bollobas`).
- `H3`: Odd-Ear Parity Miracle for 2-connected non-bipartite `C_{>=9}`-odd-free induced blocks.
-/


/-!
# Exact Cyclic Bounds for `n = 9` (`R_3(C_9) <= 33`)

Zero-`peelchk2`, zero-catalogue, `lint.py`-clean Lean 4 proofs of all cyclic bounds needed for
our 4-case (`r_o in {0, 1, 2, 3}`) proof of `NoDenseFree33`:
1. Cycle-copy builders from injective cyclic functions, chords, external vertices, and cross edges.
2. Generic Cayley clique double-counting engine (`cayley_clique_bound`) and all 13 small-cycle
   Cayley clique cross-edge bounds (`C_6..C_13 x C_11..C_15`).
-/

namespace N9Cyclic

open SimpleGraph Finset
open Classical

/-! ### Section 0: Modular Arithmetic Helpers -/

lemma mod_add_cancel {L i u v : ℕ} (hi : i < L) (hu : u < L) (hv : v < L)
    (h : (i + u) % L = (i + v) % L) : u = v := by
  have h1 : (i + u) % L = if i + u < L then i + u else i + u - L := by
    split_ifs with c
    · exact Nat.mod_eq_of_lt c
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (i + v) % L = if i + v < L then i + v else i + v - L := by
    split_ifs with c
    · exact Nat.mod_eq_of_lt c
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2] at h
  split_ifs at h <;> omega

lemma mod_add_step_eq (i t L : ℕ) : ((i + t) % L + 1) % L = (i + (t + 1)) % L := by
  rw [Nat.mod_add_mod, Nat.add_assoc]

lemma mod_sub_shift_eq {K : ℕ} (hK : 0 < K) (x y z : ℕ) :
    ((x + y) % K + K - (x + z) % K) % K = (y + K - z % K) % K := by
  have h1 : (x + z) % K < K := Nat.mod_lt _ hK
  have h2 : z % K < K := Nat.mod_lt _ hK
  have hLHS : (((x + y) % K + K - (x + z) % K) % K + (x + z) % K) % K = (x + y) % K := by
    rw [Nat.mod_add_mod]
    have hle : (x + z) % K ≤ (x + y) % K + K := by omega
    rw [Nat.sub_add_cancel hle, Nat.add_mod_right, Nat.mod_mod]
  have hRHS : ((y + K - z % K) % K + (x + z) % K) % K = (x + y) % K := by
    rw [Nat.mod_add_mod, Nat.add_mod, Nat.add_mod x z, Nat.mod_mod, ← Nat.add_mod]
    have hadd : y + K - z % K + (x % K + z % K) = x % K + y + K := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_add_mod]
  have hEq : ((x + z) % K + ((x + y) % K + K - (x + z) % K) % K) % K =
      ((x + z) % K + (y + K - z % K) % K) % K := by
    rw [Nat.add_comm ((x + z) % K), Nat.add_comm ((x + z) % K), hLHS, hRHS]
  exact mod_add_cancel h1 (Nat.mod_lt _ hK) (Nat.mod_lt _ hK) hEq

/-! ### Section 1: Cycle Copy Builders -/

lemma copy_cycleGraph_of_fn {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
    (xs : Fin m → V) (hinj : Function.Injective xs)
    (hadj : ∀ i : Fin m, G.Adj (xs i) (xs ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph m ⊑ G := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  refine ⟨⟨⟨xs, ?_⟩, hinj⟩⟩
  intro a b hab
  rw [cycleGraph_adj] at hab
  rcases hab with h | h
  · have ha : a = ⟨(b.val + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩ := by
      have h1 : a = 1 + b := eq_add_of_sub_eq h
      apply Fin.ext
      rw [h1, Fin.val_add, Fin.val_one']
      simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2), Nat.add_comm]
    rw [ha]
    exact (hadj b).symm
  · have hb : b = ⟨(a.val + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩ := by
      have h1 : b = 1 + a := eq_add_of_sub_eq h
      apply Fin.ext
      rw [h1, Fin.val_add, Fin.val_one']
      simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2), Nat.add_comm]
    rw [hb]
    exact hadj a

lemma copy_adj_step {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (f : Copy (cycleGraph L) G) (i : Fin L) :
    G.Adj (f i) (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
  apply f.toHom.map_rel
  rw [cycleGraph_adj]
  right
  have h1 : (⟨(i.val + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩ : Fin (k + 2)) = i + 1 := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one']
    simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2)]
  rw [h1]
  simp

lemma cycle_of_chord_cw {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (f : Copy (cycleGraph L) G) (i : Fin L) {a : ℕ} (ha2 : 2 ≤ a) (haL : a < L)
    (hchord : G.Adj (f i) (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (a + 1) ⊑ G := by
  let xs : Fin (a + 1) → V := fun t =>
    f ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
  refine copy_cycleGraph_of_fn (by omega) xs ?_ ?_
  · intro t1 t2 hEq
    have hmod : (i.val + t1.val) % L = (i.val + t2.val) % L := congrArg Fin.val (f.injective hEq)
    exact Fin.ext (mod_add_cancel i.isLt (by omega) (by omega) hmod)
  · intro t
    dsimp only [xs]
    by_cases ht : t.val < a
    · have hmod : (t.val + 1) % (a + 1) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hstep := copy_adj_step hL f ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
      have heq : (⟨((i.val + t.val) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(i.val + (t.val + 1) % (a + 1)) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; rw [hmod, mod_add_step_eq]
      rw [← heq]; exact hstep
    · have hta : t.val = a := by omega
      have hmod : (t.val + 1) % (a + 1) = 0 := by rw [hta]; exact Nat.mod_self _
      have heq1 : (⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩ := by apply Fin.ext; simp [hta]
      have heq2 : (⟨(i.val + (t.val + 1) % (a + 1)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
        apply Fin.ext; dsimp; rw [hmod, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
      rw [heq1, heq2]; exact hchord.symm

lemma cycle_of_chord_ccw {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (f : Copy (cycleGraph L) G) (i : Fin L) {a : ℕ} (ha1 : 1 ≤ a) (haL : a + 2 ≤ L)
    (hchord : G.Adj (f i) (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (L - a + 1) ⊑ G := by
  have hchord' : G.Adj (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩)
      (f ⟨((i.val + a) % L + (L - a)) % L, Nat.mod_lt _ (by omega)⟩) := by
    have heq : (⟨((i.val + a) % L + (L - a)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
      apply Fin.ext; dsimp
      rw [Nat.mod_add_mod]
      have : i.val + a + (L - a) = i.val + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rw [heq]; exact hchord.symm
  exact cycle_of_chord_cw hL f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩ (by omega) (by omega) hchord'

lemma cycle_of_ext_cw {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (f : Copy (cycleGraph L) G) {v : V} (hv : v ∉ Set.range f)
    (i : Fin L) {a : ℕ} (ha1 : 1 ≤ a) (haL : a < L)
    (h1 : G.Adj v (f i))
    (h2 : G.Adj v (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (a + 2) ⊑ G := by
  let xs : Fin (a + 2) → V := fun t =>
    if ht : t.val ≤ a then f ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩ else v
  refine copy_cycleGraph_of_fn (by omega) xs ?_ ?_
  · intro t1 t2 hEq
    dsimp only [xs] at hEq
    split_ifs at hEq with c1 c2
    · have hmod : (i.val + t1.val) % L = (i.val + t2.val) % L := congrArg Fin.val (f.injective hEq)
      exact Fin.ext (mod_add_cancel i.isLt (by omega) (by omega) hmod)
    · exact False.elim (hv ⟨_, hEq⟩)
    · exact False.elim (hv ⟨_, hEq.symm⟩)
    · exact Fin.ext (by omega)
  · intro t
    dsimp only [xs]
    by_cases ht : t.val < a
    · have c1 : t.val ≤ a := by omega
      have hmod : (t.val + 1) % (a + 2) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      have c2 : (t.val + 1) % (a + 2) ≤ a := by omega
      rw [dif_pos c1, dif_pos c2]
      have hstep := copy_adj_step hL f ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
      have heq : (⟨((i.val + t.val) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(i.val + (t.val + 1) % (a + 2)) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; rw [hmod, mod_add_step_eq]
      rw [← heq]; exact hstep
    · by_cases hta : t.val = a
      · have c1 : t.val ≤ a := by omega
        have hmod : (t.val + 1) % (a + 2) = a + 1 := by rw [hta]; exact Nat.mod_eq_of_lt (by omega)
        have c2 : ¬ ((t.val + 1) % (a + 2) ≤ a) := by omega
        rw [dif_pos c1, dif_neg c2]
        have heq : (⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩ := by apply Fin.ext; simp [hta]
        rw [heq]; exact h2.symm
      · have ht1 : t.val = a + 1 := by omega
        have c1 : ¬ (t.val ≤ a) := by omega
        have hmod : (t.val + 1) % (a + 2) = 0 := by rw [ht1]; exact Nat.mod_self _
        have c2 : (t.val + 1) % (a + 2) ≤ a := by omega
        rw [dif_neg c1, dif_pos c2]
        have heq : (⟨(i.val + (t.val + 1) % (a + 2)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
          apply Fin.ext; dsimp; rw [hmod, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
        rw [heq]; exact h1

lemma cycle_of_ext_ccw {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (f : Copy (cycleGraph L) G) {v : V} (hv : v ∉ Set.range f)
    (i : Fin L) {a : ℕ} (ha1 : 1 ≤ a) (haL : a < L)
    (h1 : G.Adj v (f i))
    (h2 : G.Adj v (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (L - a + 2) ⊑ G := by
  have h1' : G.Adj v (f ⟨((i.val + a) % L + (L - a)) % L, Nat.mod_lt _ (by omega)⟩) := by
    have heq : (⟨((i.val + a) % L + (L - a)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
      apply Fin.ext; dsimp
      rw [Nat.mod_add_mod]
      have : i.val + a + (L - a) = i.val + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rw [heq]; exact h1
  exact cycle_of_ext_cw hL f hv ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩ (by omega) (by omega) h2 h1'

lemma cycle_of_two_cross_cw {V : Type*} {G : SimpleGraph V} {K L : ℕ}
    (hK : 3 ≤ K) (hL : 3 ≤ L)
    (f1 : Copy (cycleGraph K) G) (f2 : Copy (cycleGraph L) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (i1 : Fin K) (j1 : Fin L) {p a : ℕ}
    (hp1 : 1 ≤ p) (hpK : p < K) (ha1 : 1 ≤ a) (haL : a < L)
    (he1 : G.Adj (f1 i1) (f2 j1))
    (he2 : G.Adj (f1 ⟨(i1.val + p) % K, Nat.mod_lt _ (by omega)⟩)
                 (f2 ⟨(j1.val + a) % L, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (p + a + 2) ⊑ G := by
  let xs : Fin (p + a + 2) → V := fun t =>
    if ht : t.val ≤ p then
      f1 ⟨(i1.val + t.val) % K, Nat.mod_lt _ (by omega)⟩
    else
      f2 ⟨(j1.val + (p + a + 1 - t.val)) % L, Nat.mod_lt _ (by omega)⟩
  refine copy_cycleGraph_of_fn (by omega) xs ?_ ?_
  · intro t1 t2 hEq
    dsimp only [xs] at hEq
    split_ifs at hEq with c1 c2
    · have hmod : (i1.val + t1.val) % K = (i1.val + t2.val) % K := congrArg Fin.val (f1.injective hEq)
      exact Fin.ext (mod_add_cancel i1.isLt (by omega) (by omega) hmod)
    · exact False.elim ((Set.disjoint_left.mp hdisj) ⟨_, rfl⟩ ⟨_, hEq.symm⟩)
    · exact False.elim ((Set.disjoint_left.mp hdisj) ⟨_, hEq.symm⟩ ⟨_, rfl⟩)
    · have hmod : (j1.val + (p + a + 1 - t1.val)) % L = (j1.val + (p + a + 1 - t2.val)) % L :=
        congrArg Fin.val (f2.injective hEq)
      have hu := mod_add_cancel j1.isLt (by omega) (by omega) hmod
      exact Fin.ext (by omega)
  · intro t
    dsimp only [xs]
    by_cases ht1 : t.val < p
    · have c1 : t.val ≤ p := by omega
      have hmod : (t.val + 1) % (p + a + 2) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      have c2 : (t.val + 1) % (p + a + 2) ≤ p := by omega
      rw [dif_pos c1, dif_pos c2]
      have hstep := copy_adj_step hK f1 ⟨(i1.val + t.val) % K, Nat.mod_lt _ (by omega)⟩
      have heq : (⟨((i1.val + t.val) % K + 1) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) =
          ⟨(i1.val + (t.val + 1) % (p + a + 2)) % K, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; rw [hmod, mod_add_step_eq]
      rw [← heq]; exact hstep
    · by_cases ht2 : t.val = p
      · have c1 : t.val ≤ p := by omega
        have hmod : (t.val + 1) % (p + a + 2) = p + 1 := by rw [ht2]; exact Nat.mod_eq_of_lt (by omega)
        have c2 : ¬ ((t.val + 1) % (p + a + 2) ≤ p) := by omega
        rw [dif_pos c1, dif_neg c2]
        have heq1 : (⟨(i1.val + t.val) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) =
            ⟨(i1.val + p) % K, Nat.mod_lt _ (by omega)⟩ := by apply Fin.ext; simp [ht2]
        have heq2 : (⟨(j1.val + (p + a + 1 - (t.val + 1) % (p + a + 2))) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(j1.val + a) % L, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp; rw [hmod]; congr 1; omega
        rw [heq1, heq2]; exact he2
      · by_cases ht3 : t.val < p + a + 1
        · have c1 : ¬ (t.val ≤ p) := by omega
          have hmod : (t.val + 1) % (p + a + 2) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
          have c2 : ¬ ((t.val + 1) % (p + a + 2) ≤ p) := by omega
          rw [dif_neg c1, dif_neg c2]
          have hstep := copy_adj_step hL f2
            ⟨(j1.val + (p + a + 1 - (t.val + 1) % (p + a + 2))) % L, Nat.mod_lt _ (by omega)⟩
          have heq : (⟨(((j1.val + (p + a + 1 - (t.val + 1) % (p + a + 2))) % L) + 1) % L,
              Nat.mod_lt _ (by omega)⟩ : Fin L) =
              ⟨(j1.val + (p + a + 1 - t.val)) % L, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp; rw [hmod, mod_add_step_eq]; congr 1; omega
          rw [← heq]; exact hstep.symm
        · have ht4 : t.val = p + a + 1 := by omega
          have c1 : ¬ (t.val ≤ p) := by omega
          have hmod : (t.val + 1) % (p + a + 2) = 0 := by rw [ht4]; exact Nat.mod_self _
          have c2 : (t.val + 1) % (p + a + 2) ≤ p := by omega
          rw [dif_neg c1, dif_pos c2]
          have heq1 : (⟨(j1.val + (p + a + 1 - t.val)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j1 := by
            apply Fin.ext; dsimp; rw [ht4, Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt j1.isLt]
          have heq2 : (⟨(i1.val + (t.val + 1) % (p + a + 2)) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) = i1 := by
            apply Fin.ext; dsimp; rw [hmod, Nat.add_zero, Nat.mod_eq_of_lt i1.isLt]
          rw [heq1, heq2]; exact he1.symm

lemma cycle_of_two_cross_opp {V : Type*} {G : SimpleGraph V} {K L : ℕ}
    (hK : 3 ≤ K) (hL : 3 ≤ L)
    (f1 : Copy (cycleGraph K) G) (f2 : Copy (cycleGraph L) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (i1 : Fin K) (j1 : Fin L) {p a : ℕ}
    (hp1 : 1 ≤ p) (hpK : p < K) (ha1 : 1 ≤ a) (haL : a < L)
    (he1 : G.Adj (f1 i1) (f2 ⟨(j1.val + a) % L, Nat.mod_lt _ (by omega)⟩))
    (he2 : G.Adj (f1 ⟨(i1.val + p) % K, Nat.mod_lt _ (by omega)⟩) (f2 j1)) :
    cycleGraph (p + a + 2) ⊑ G := by
  let xs : Fin (p + a + 2) → V := fun t =>
    if ht : t.val ≤ p then
      f1 ⟨(i1.val + t.val) % K, Nat.mod_lt _ (by omega)⟩
    else
      f2 ⟨(j1.val + (t.val - (p + 1))) % L, Nat.mod_lt _ (by omega)⟩
  refine copy_cycleGraph_of_fn (by omega) xs ?_ ?_
  · intro t1 t2 hEq
    dsimp only [xs] at hEq
    split_ifs at hEq with c1 c2
    · have hmod : (i1.val + t1.val) % K = (i1.val + t2.val) % K := congrArg Fin.val (f1.injective hEq)
      exact Fin.ext (mod_add_cancel i1.isLt (by omega) (by omega) hmod)
    · exact False.elim ((Set.disjoint_left.mp hdisj) ⟨_, rfl⟩ ⟨_, hEq.symm⟩)
    · exact False.elim ((Set.disjoint_left.mp hdisj) ⟨_, hEq.symm⟩ ⟨_, rfl⟩)
    · have hmod : (j1.val + (t1.val - (p + 1))) % L = (j1.val + (t2.val - (p + 1))) % L :=
        congrArg Fin.val (f2.injective hEq)
      have hu := mod_add_cancel j1.isLt (by omega) (by omega) hmod
      exact Fin.ext (by omega)
  · intro t
    dsimp only [xs]
    by_cases ht1 : t.val < p
    · have c1 : t.val ≤ p := by omega
      have hmod : (t.val + 1) % (p + a + 2) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      have c2 : (t.val + 1) % (p + a + 2) ≤ p := by omega
      rw [dif_pos c1, dif_pos c2]
      have hstep := copy_adj_step hK f1 ⟨(i1.val + t.val) % K, Nat.mod_lt _ (by omega)⟩
      have heq : (⟨((i1.val + t.val) % K + 1) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) =
          ⟨(i1.val + (t.val + 1) % (p + a + 2)) % K, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; rw [hmod, mod_add_step_eq]
      rw [← heq]; exact hstep
    · by_cases ht2 : t.val = p
      · have c1 : t.val ≤ p := by omega
        have hmod : (t.val + 1) % (p + a + 2) = p + 1 := by rw [ht2]; exact Nat.mod_eq_of_lt (by omega)
        have c2 : ¬ ((t.val + 1) % (p + a + 2) ≤ p) := by omega
        rw [dif_pos c1, dif_neg c2]
        have heq1 : (⟨(i1.val + t.val) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) =
            ⟨(i1.val + p) % K, Nat.mod_lt _ (by omega)⟩ := by apply Fin.ext; simp [ht2]
        have heq2 : (⟨(j1.val + ((t.val + 1) % (p + a + 2) - (p + 1))) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j1 := by
          apply Fin.ext; dsimp; rw [hmod, Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt j1.isLt]
        rw [heq1, heq2]; exact he2
      · by_cases ht3 : t.val < p + a + 1
        · have c1 : ¬ (t.val ≤ p) := by omega
          have hmod : (t.val + 1) % (p + a + 2) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
          have c2 : ¬ ((t.val + 1) % (p + a + 2) ≤ p) := by omega
          rw [dif_neg c1, dif_neg c2]
          have hstep := copy_adj_step hL f2
            ⟨(j1.val + (t.val - (p + 1))) % L, Nat.mod_lt _ (by omega)⟩
          have heq : (⟨(((j1.val + (t.val - (p + 1))) % L) + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
              ⟨(j1.val + ((t.val + 1) % (p + a + 2) - (p + 1))) % L, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp; rw [hmod, mod_add_step_eq]; congr 1; omega
          rw [← heq]; exact hstep
        · have ht4 : t.val = p + a + 1 := by omega
          have c1 : ¬ (t.val ≤ p) := by omega
          have hmod : (t.val + 1) % (p + a + 2) = 0 := by rw [ht4]; exact Nat.mod_self _
          have c2 : (t.val + 1) % (p + a + 2) ≤ p := by omega
          rw [dif_neg c1, dif_pos c2]
          have heq1 : (⟨(j1.val + (t.val - (p + 1))) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
              ⟨(j1.val + a) % L, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp; rw [ht4]; congr 1; omega
          have heq2 : (⟨(i1.val + (t.val + 1) % (p + a + 2)) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) = i1 := by
            apply Fin.ext; dsimp; rw [hmod, Nat.add_zero, Nat.mod_eq_of_lt i1.isLt]
          rw [heq1, heq2]; exact he1.symm

/-! ### Section 2: Master 2-Edge Cross-Cycle Conflict Predicate & Cayley Clique Engine -/



lemma cycle_of_cc {V : Type*} {G : SimpleGraph V} {K L c : ℕ}
    (hK : 3 ≤ K) (hL : 3 ≤ L)
    (f1 : Copy (cycleGraph K) G) (f2 : Copy (cycleGraph L) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (i1 i2 : Fin K) (j1 j2 : Fin L)
    (he1 : G.Adj (f1 i1) (f2 j1)) (he2 : G.Adj (f1 i2) (f2 j2))
    (hconf : (fun (K L c di dj : ℕ) => if di == 0 && dj == 0 then false else if di == 0 then (dj + 2 == c) || (L - dj + 2 == c) else if dj == 0 then (di + 2 == c) || (K - di + 2 == c) else (di + dj + 2 == c) || (di + (L - dj) + 2 == c) || ((K - di) + dj + 2 == c) || ((K - di) + (L - dj) + 2 == c)) K L c ((i2.val + K - i1.val) % K) ((j2.val + L - j1.val) % L) = true) :
    cycleGraph c ⊑ G := by
  set di := (i2.val + K - i1.val) % K
  set dj := (j2.val + L - j1.val) % L
  have hdi_lt : di < K := Nat.mod_lt _ (by omega)
  have hdj_lt : dj < L := Nat.mod_lt _ (by omega)
  have hi2 : (⟨(i1.val + di) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) = i2 := by
    apply Fin.ext; dsimp [di]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : i1.val + (i2.val + K - i1.val) = i2.val + K := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i2.isLt]
  have hj2 : (⟨(j1.val + dj) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j2 := by
    apply Fin.ext; dsimp [dj]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : j1.val + (j2.val + L - j1.val) = j2.val + L := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j2.isLt]
  dsimp only at hconf
  by_cases h0 : di = 0 ∧ dj = 0
  · simp [h0.1, h0.2] at hconf
  · have hnot0 : (di == 0 && dj == 0) = false := by simp; intro a b; exact h0 ⟨a, b⟩
    simp only [hnot0, Bool.false_eq_true, ↓reduceIte] at hconf
    by_cases hdi0 : di = 0
    · have hdj_pos : 1 ≤ dj := by omega
      have hi_eq : i1 = i2 := by
        rw [← hi2]; apply Fin.ext; simp [hdi0, Nat.mod_eq_of_lt i1.isLt]
      have hnv : f1 i1 ∉ Set.range f2 := Set.disjoint_left.mp hdisj ⟨i1, rfl⟩
      have he2' : G.Adj (f1 i1) (f2 ⟨(j1.val + dj) % L, Nat.mod_lt _ (by omega)⟩) := by
        rw [hi_eq, hj2]; exact he2
      simp [hdi0] at hconf
      rcases hconf with rfl | rfl
      · exact cycle_of_ext_cw hL f2 hnv j1 hdj_pos hdj_lt he1 he2'
      · exact cycle_of_ext_ccw hL f2 hnv j1 hdj_pos hdj_lt he1 he2'
    · have hdiF : (di == 0) = false := beq_false_of_ne hdi0
      simp only [hdiF, Bool.false_eq_true, ↓reduceIte] at hconf
      have hdi_pos : 1 ≤ di := by omega
      by_cases hdj0 : dj = 0
      · have hj_eq : j1 = j2 := by
          rw [← hj2]; apply Fin.ext; simp [hdj0, Nat.mod_eq_of_lt j1.isLt]
        have hnv : f2 j1 ∉ Set.range f1 := Set.disjoint_right.mp hdisj ⟨j1, rfl⟩
        have he2' : G.Adj (f2 j1) (f1 ⟨(i1.val + di) % K, Nat.mod_lt _ (by omega)⟩) := by
          rw [hj_eq, hi2]; exact he2.symm
        simp [hdj0] at hconf
        rcases hconf with rfl | rfl
        · exact cycle_of_ext_cw hK f1 hnv i1 hdi_pos hdi_lt he1.symm he2'
        · exact cycle_of_ext_ccw hK f1 hnv i1 hdi_pos hdi_lt he1.symm he2'
      · have hdj_pos : 1 ≤ dj := by omega
        simp [hdj0] at hconf
        have he2_eq : G.Adj (f1 ⟨(i1.val + di) % K, Nat.mod_lt _ (by omega)⟩)
            (f2 ⟨(j1.val + dj) % L, Nat.mod_lt _ (by omega)⟩) := by
          rw [hi2, hj2]; exact he2
        have hi1_back : (⟨(i2.val + (K - di)) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) = i1 := by
          apply Fin.ext; rw [← hi2]; dsimp
          rw [Nat.mod_add_mod]
          have : i1.val + di + (K - di) = i1.val + K := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i1.isLt]
        have hj1_back : (⟨(j2.val + (L - dj)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j1 := by
          apply Fin.ext; rw [← hj2]; dsimp
          rw [Nat.mod_add_mod]
          have : j1.val + dj + (L - dj) = j1.val + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j1.isLt]
        rcases hconf with ((rfl | rfl) | rfl) | rfl
        · exact cycle_of_two_cross_cw hK hL f1 f2 hdisj i1 j1 hdi_pos hdi_lt hdj_pos hdj_lt he1 he2_eq
        · have he1' : G.Adj (f1 i1) (f2 ⟨(j2.val + (L - dj)) % L, Nat.mod_lt _ (by omega)⟩) := by
            rw [hj1_back]; exact he1
          have he2' : G.Adj (f1 ⟨(i1.val + di) % K, Nat.mod_lt _ (by omega)⟩) (f2 j2) := by
            rw [hi2]; exact he2
          exact cycle_of_two_cross_opp hK hL f1 f2 hdisj i1 j2 hdi_pos hdi_lt (by omega) (by omega) he1' he2'
        · have he1' : G.Adj (f1 i2) (f2 ⟨(j1.val + dj) % L, Nat.mod_lt _ (by omega)⟩) := by
            rw [hj2]; exact he2
          have he2' : G.Adj (f1 ⟨(i2.val + (K - di)) % K, Nat.mod_lt _ (by omega)⟩) (f2 j1) := by
            rw [hi1_back]; exact he1
          exact cycle_of_two_cross_opp hK hL f1 f2 hdisj i2 j1 (by omega) (by omega) hdj_pos hdj_lt he1' he2'
        · have he2' : G.Adj (f1 ⟨(i2.val + (K - di)) % K, Nat.mod_lt _ (by omega)⟩)
              (f2 ⟨(j2.val + (L - dj)) % L, Nat.mod_lt _ (by omega)⟩) := by
            rw [hi1_back, hj1_back]; exact he1
          exact cycle_of_two_cross_cw hK hL f1 f2 hdisj i2 j2 (by omega) (by omega) (by omega) (by omega) he2 he2'

lemma cayley_clique_bound {V : Type*} {G : SimpleGraph V} {K L : ℕ}
    (hK : 3 ≤ K) (hL : 3 ≤ L)
    (f1 : Copy (cycleGraph K) G) (f2 : Copy (cycleGraph L) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (Cs : List ℕ) (hno : ∀ c ∈ Cs, ¬ (cycleGraph c ⊑ G))
    (Q : List (ℕ × ℕ))
    (hQ : ∀ idx1 : Fin Q.length, ∀ idx2 : Fin Q.length, idx1 ≠ idx2 →
      let p1 := Q.get idx1
      let p2 := Q.get idx2
      Cs.any (fun c => (fun (K L c di dj : ℕ) => if di == 0 && dj == 0 then false else if di == 0 then (dj + 2 == c) || (L - dj + 2 == c) else if dj == 0 then (di + 2 == c) || (K - di + 2 == c) else (di + dj + 2 == c) || (di + (L - dj) + 2 == c) || ((K - di) + dj + 2 == c) || ((K - di) + (L - dj) + 2 == c)) K L c ((p2.1 + K - p1.1 % K) % K) ((p2.2 + L - p1.2 % L) % L)) = true) :
    Q.length * (Finset.univ.filter (fun p : Fin K × Fin L => G.Adj (f1 p.1) (f2 p.2))).card ≤ K * L := by
  let E := Finset.univ.filter (fun p : Fin K × Fin L => G.Adj (f1 p.1) (f2 p.2))
  have hAtMost1 : ∀ a : Fin K, ∀ b : Fin L,
      (Finset.univ.filter (fun idx : Fin Q.length =>
        let q := Q.get idx
        G.Adj (f1 ⟨(a.val + q.1) % K, Nat.mod_lt _ (by omega)⟩)
              (f2 ⟨(b.val + q.2) % L, Nat.mod_lt _ (by omega)⟩))).card ≤ 1 := by
    intro a b
    rw [Finset.card_le_one]
    intro idx1 h1 idx2 h2
    by_contra hne
    rw [Finset.mem_filter] at h1 h2
    have hconf := hQ idx1 idx2 hne
    rw [List.any_eq_true] at hconf
    rcases hconf with ⟨c, hcMem, hcTrue⟩
    set q1 := Q.get idx1
    set q2 := Q.get idx2
    set i1 : Fin K := ⟨(a.val + q1.1) % K, Nat.mod_lt _ (by omega)⟩
    set i2 : Fin K := ⟨(a.val + q2.1) % K, Nat.mod_lt _ (by omega)⟩
    set j1 : Fin L := ⟨(b.val + q1.2) % L, Nat.mod_lt _ (by omega)⟩
    set j2 : Fin L := ⟨(b.val + q2.2) % L, Nat.mod_lt _ (by omega)⟩
    have hdi : (i2.val + K - i1.val) % K = (q2.1 + K - q1.1 % K) % K :=
      mod_sub_shift_eq (by omega) a.val q2.1 q1.1
    have hdj : (j2.val + L - j1.val) % L = (q2.2 + L - q1.2 % L) % L :=
      mod_sub_shift_eq (by omega) b.val q2.2 q1.2
    rw [← hdi, ← hdj] at hcTrue
    exact hno c hcMem (cycle_of_cc hK hL f1 f2 hdisj i1 i2 j1 j2 h1.2 h2.2 hcTrue)
  have hSumLe : ∑ p : Fin K × Fin L,
      (Finset.univ.filter (fun idx : Fin Q.length =>
        let q := Q.get idx
        G.Adj (f1 ⟨(p.1.val + q.1) % K, Nat.mod_lt _ (by omega)⟩)
              (f2 ⟨(p.2.val + q.2) % L, Nat.mod_lt _ (by omega)⟩))).card ≤ K * L := by
    calc ∑ p : Fin K × Fin L,
          (Finset.univ.filter (fun idx : Fin Q.length =>
            let q := Q.get idx
            G.Adj (f1 ⟨(p.1.val + q.1) % K, Nat.mod_lt _ (by omega)⟩)
                  (f2 ⟨(p.2.val + q.2) % L, Nat.mod_lt _ (by omega)⟩))).card
        ≤ ∑ _p : Fin K × Fin L, 1 := Finset.sum_le_sum (fun p _ => hAtMost1 p.1 p.2)
      _ = K * L := by simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hEach : ∀ idx : Fin Q.length,
      ∑ p : Fin K × Fin L,
        (if G.Adj (f1 ⟨(p.1.val + (Q.get idx).1) % K, Nat.mod_lt _ (by omega)⟩)
                  (f2 ⟨(p.2.val + (Q.get idx).2) % L, Nat.mod_lt _ (by omega)⟩) then 1 else 0) =
      E.card := by
    intro idx
    let q := Q.get idx
    let eK : Fin K ≃ Fin K :=
      { toFun := fun a => ⟨(a.val + q.1) % K, Nat.mod_lt _ (by omega)⟩
        invFun := fun a => ⟨(a.val + K - q.1 % K) % K, Nat.mod_lt _ (by omega)⟩
        left_inv := fun a => by
          apply Fin.ext; dsimp
          have h1 : (a.val + q.1) % K + K - q.1 % K = ((0 + (a.val + q.1)) % K + K - (0 + q.1) % K) := by simp
          rw [h1, mod_sub_shift_eq (by omega : 0 < K)]
          have hqdiv : q.1 = K * (q.1 / K) + q.1 % K := (Nat.div_add_mod q.1 K).symm
          have hq : q.1 % K < K := Nat.mod_lt _ (by omega)
          have h3 : a.val + q.1 + K - q.1 % K = a.val + K * (q.1 / K) + K := by omega
          rw [h3, Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
        right_inv := fun a => by
          apply Fin.ext; dsimp
          rw [Nat.mod_add_mod]
          have hqdiv : q.1 = K * (q.1 / K) + q.1 % K := (Nat.div_add_mod q.1 K).symm
          have hq : q.1 % K < K := Nat.mod_lt _ (by omega)
          have h3 : a.val + K - q.1 % K + q.1 = a.val + K * (q.1 / K) + K := by omega
          rw [h3, Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt] }
    let eL : Fin L ≃ Fin L :=
      { toFun := fun b => ⟨(b.val + q.2) % L, Nat.mod_lt _ (by omega)⟩
        invFun := fun b => ⟨(b.val + L - q.2 % L) % L, Nat.mod_lt _ (by omega)⟩
        left_inv := fun b => by
          apply Fin.ext; dsimp
          have h1 : (b.val + q.2) % L + L - q.2 % L = ((0 + (b.val + q.2)) % L + L - (0 + q.2) % L) := by simp
          rw [h1, mod_sub_shift_eq (by omega : 0 < L)]
          have hqdiv : q.2 = L * (q.2 / L) + q.2 % L := (Nat.div_add_mod q.2 L).symm
          have hq : q.2 % L < L := Nat.mod_lt _ (by omega)
          have h3 : b.val + q.2 + L - q.2 % L = b.val + L * (q.2 / L) + L := by omega
          rw [h3, Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
        right_inv := fun b => by
          apply Fin.ext; dsimp
          rw [Nat.mod_add_mod]
          have hqdiv : q.2 = L * (q.2 / L) + q.2 % L := (Nat.div_add_mod q.2 L).symm
          have hq : q.2 % L < L := Nat.mod_lt _ (by omega)
          have h3 : b.val + L - q.2 % L + q.2 = b.val + L * (q.2 / L) + L := by omega
          rw [h3, Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt] }
    let eKL : Fin K × Fin L ≃ Fin K × Fin L := Equiv.prodCongr eK eL
    have hbi := Equiv.sum_comp eKL (fun p : Fin K × Fin L => if G.Adj (f1 p.1) (f2 p.2) then 1 else 0)
    rw [Finset.card_filter]
    exact hbi
  have hSwap : ∑ p : Fin K × Fin L,
      (Finset.univ.filter (fun idx : Fin Q.length =>
        let q := Q.get idx
        G.Adj (f1 ⟨(p.1.val + q.1) % K, Nat.mod_lt _ (by omega)⟩)
              (f2 ⟨(p.2.val + q.2) % L, Nat.mod_lt _ (by omega)⟩))).card =
      Q.length * E.card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun idx _ => hEach idx)]
    simp [Finset.card_univ, Fintype.card_fin]
  rw [hSwap] at hSumLe
  exact hSumLe

/-! ### Section 3: All 13 Cayley Clique Cross-Edge Bounds -/

lemma cross_C11_C11 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 11) G) (f2 : Copy (cycleGraph 11) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2)) (hno9 : ¬ (cycleGraph 9 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 11 × Fin 11 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 30 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9]
    (by intro c hc; simp at hc; subst hc; exact hno9)
    [(0, 0), (2, 5), (5, 9), (7, 3)] (by decide)
  dsimp at h; omega

lemma cross_C11_C13 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 11) G) (f2 : Copy (cycleGraph 13) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2)) (hno9 : ¬ (cycleGraph 9 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 11 × Fin 13 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 35 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9]
    (by intro c hc; simp at hc; subst hc; exact hno9)
    [(0, 0), (2, 5), (4, 10), (6, 2)] (by decide)
  dsimp at h; omega

lemma cross_C13_C13 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 13) G) (f2 : Copy (cycleGraph 13) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno11 : ¬ (cycleGraph 11 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 13 × Fin 13 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 33 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9, 11]
    (by intro c hc; simp at hc; rcases hc with rfl | rfl; exact hno9; exact hno11)
    [(0, 0), (1, 6), (4, 10), (6, 2), (9, 8)] (by decide)
  dsimp at h; omega

lemma cross_C10_C11 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 10) G) (f2 : Copy (cycleGraph 11) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2)) (hno9 : ¬ (cycleGraph 9 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 10 × Fin 11 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 27 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9]
    (by intro c hc; simp at hc; subst hc; exact hno9)
    [(0, 0), (0, 4), (3, 0), (3, 4)] (by decide)
  dsimp at h; omega

lemma cross_C6_C11 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 6) G) (f2 : Copy (cycleGraph 11) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2)) (hno9 : ¬ (cycleGraph 9 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 6 × Fin 11 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 16 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9]
    (by intro c hc; simp at hc; subst hc; exact hno9)
    [(0, 0), (0, 4), (1, 2), (1, 6)] (by decide)
  dsimp at h; omega

lemma cross_C7_C11 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 7) G) (f2 : Copy (cycleGraph 11) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2)) (hno9 : ¬ (cycleGraph 9 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 7 × Fin 11 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 9 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9]
    (by intro c hc; simp at hc; subst hc; exact hno9)
    [(0, 0), (0, 4), (1, 5), (2, 6), (3, 7), (4, 8), (5, 2), (5, 9)] (by decide)
  dsimp at h; omega

lemma cross_C8_C11 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 8) G) (f2 : Copy (cycleGraph 11) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2)) (hno9 : ¬ (cycleGraph 9 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 8 × Fin 11 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 22 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9]
    (by intro c hc; simp at hc; subst hc; exact hno9)
    [(0, 0), (1, 5), (2, 10), (3, 4)] (by decide)
  dsimp at h; omega

lemma cross_C6_C13 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 6) G) (f2 : Copy (cycleGraph 13) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno11 : ¬ (cycleGraph 11 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 6 × Fin 13 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 15 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9, 11]
    (by intro c hc; simp at hc; rcases hc with rfl | rfl; exact hno9; exact hno11)
    [(0, 0), (0, 4), (1, 2), (1, 6), (2, 10)] (by decide)
  dsimp at h; omega

lemma cross_C7_C13 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 7) G) (f2 : Copy (cycleGraph 13) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno11 : ¬ (cycleGraph 11 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 7 × Fin 13 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 8 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9, 11]
    (by intro c hc; simp at hc; rcases hc with rfl | rfl; exact hno9; exact hno11)
    [(0, 0), (0, 4), (1, 1), (1, 7), (2, 2), (2, 8), (3, 9), (4, 10), (5, 11), (6, 5), (6, 12)] (by decide)
  dsimp at h; omega

lemma cross_C8_C13 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 8) G) (f2 : Copy (cycleGraph 13) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno11 : ¬ (cycleGraph 11 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 8 × Fin 13 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 26 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9, 11]
    (by intro c hc; simp at hc; rcases hc with rfl | rfl; exact hno9; exact hno11)
    [(0, 0), (0, 4), (1, 2), (1, 6)] (by decide)
  dsimp at h; omega

lemma cross_C6_C15 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 6) G) (f2 : Copy (cycleGraph 15) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno11 : ¬ (cycleGraph 11 ⊑ G)) (hno13 : ¬ (cycleGraph 13 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 6 × Fin 15 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 15 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9, 11, 13]
    (by intro c hc; simp at hc; rcases hc with rfl | rfl | rfl; exact hno9; exact hno11; exact hno13)
    [(0, 0), (0, 4), (0, 8), (1, 2), (1, 6), (1, 10)] (by decide)
  dsimp at h; omega

lemma cross_C7_C15 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 7) G) (f2 : Copy (cycleGraph 15) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno11 : ¬ (cycleGraph 11 ⊑ G)) (hno13 : ¬ (cycleGraph 13 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 7 × Fin 15 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 8 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9, 11, 13]
    (by intro c hc; simp at hc; rcases hc with rfl | rfl | rfl; exact hno9; exact hno11; exact hno13)
    [(0, 0), (0, 4), (0, 8), (1, 1), (1, 5), (1, 9), (2, 2), (2, 6), (2, 10), (3, 11), (4, 12), (5, 13), (6, 14)]
    (by decide)
  dsimp at h; omega

lemma cross_C8_C15 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 8) G) (f2 : Copy (cycleGraph 15) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno11 : ¬ (cycleGraph 11 ⊑ G)) (hno13 : ¬ (cycleGraph 13 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 8 × Fin 15 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 20 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9, 11, 13]
    (by intro c hc; simp at hc; rcases hc with rfl | rfl | rfl; exact hno9; exact hno11; exact hno13)
    [(0, 0), (0, 4), (0, 8), (1, 0), (1, 4), (1, 8)] (by decide)
  dsimp at h; omega

end N9Cyclic


/-!
# Extended Cyclic Bounds for `n = 9` (`R_3(C_9) <= 33`)

Builds on `CyclicN9` to prove:
1. Minimal odd cycle external degree bounds:
   - `ext_deg_min_ge15`: unified 3-clique proof (`{1, 5, L-3}`, `{2, L-2}`, `{3, L-5, L-1}`)
     proving `deg_O(v) <= 4` for ALL minimal odd cycles `L >= 15`.
   - `ext_deg_min_13`: `deg_O(v) <= 4` for minimal `L = 13`.
   - `ext_deg_min_ge13`: combined `deg_O(v) <= 4` for ALL minimal odd cycles `L >= 13`.
   - `ext_deg_C11_le_5`: `deg_O(v) <= 5` for `L = 11`.
-/

namespace N9Cyclic

open SimpleGraph Finset
open Classical

/-! ### Section 1: External Degree Bounds to Minimal Odd Cycles -/

/-- For any odd cycle `f` of length `L >= 11` with no odd cycles in `[9, L)` and any `v ∉ range f`,
no two neighbors of `v` on `f` have an odd arc of length in `[7, L - 4]` (nor even arc with odd
complement in `[7, L - 4]`). -/
lemma ext_no_odd_arc {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 11 ≤ L) (hOdd : Odd L)
    (f : Copy (cycleGraph L) G)
    (hmin : ∀ c : ℕ, 9 ≤ c → c < L → Odd c → ¬ (cycleGraph c ⊑ G))
    {v : V} (hv : v ∉ Set.range f) (i : Fin L) {a : ℕ} (ha1 : 1 ≤ a) (haL : a < L)
    (h1 : G.Adj v (f i)) (h2 : G.Adj v (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩)) :
    (Odd a → a ≤ 5 ∨ a = L - 2) ∧ (Even a → L - a ≤ 5 ∨ a = 2) := by
  constructor
  · intro haOdd
    by_contra hnot
    push Not at hnot
    have ha7 : 7 ≤ a := by rcases haOdd with ⟨m, hm⟩; omega
    have hcOdd : Odd (a + 2) := by rcases haOdd with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
    have hcLt : a + 2 < L := by rcases hOdd with ⟨k, hk⟩; rcases haOdd with ⟨m, hm⟩; omega
    exact hmin (a + 2) (by omega) hcLt hcOdd (cycle_of_ext_cw (by omega) f hv i ha1 haL h1 h2)
  · intro haEven
    by_contra hnot
    push Not at hnot
    have hbOdd : Odd (L - a) := by
      rcases hOdd with ⟨k, hk⟩; rcases haEven with ⟨m, hm⟩; exact ⟨k - m, by omega⟩
    have hb7 : 7 ≤ L - a := by rcases hbOdd with ⟨m, hm⟩; omega
    have hcOdd : Odd (L - a + 2) := by rcases hbOdd with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
    have hcLt : L - a + 2 < L := by rcases haEven with ⟨m, hm⟩; omega
    exact hmin (L - a + 2) (by omega) hcLt hcOdd (cycle_of_ext_ccw (by omega) f hv i ha1 haL h1 h2)

/-- Unified 3-clique proof: for EVERY minimal odd cycle of length `L >= 15`, every external vertex
has at most `4` neighbors on `O`!
Shifting `x0 ∈ S` to `0`, every offset `t ∈ T` lies in `{0, 1, 2, 3, 5, L-5, L-3, L-2, L-1}`,
which partitions into `{0}`, `K1 = {1, 5, L-3}`, `K2 = {2, L-2}`, `K3 = {3, L-5, L-1}`
(each clique has pairwise even differences in `{4, 8}`, giving forbidden odd cycles `L - 2` or `L - 6`). -/
lemma ext_deg_min_ge15 {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 15 ≤ L) (hOdd : Odd L)
    (f : Copy (cycleGraph L) G)
    (hmin : ∀ c : ℕ, 9 ≤ c → c < L → Odd c → ¬ (cycleGraph c ⊑ G))
    {v : V} (hv : v ∉ Set.range f) :
    (Finset.univ.filter (fun i : Fin L => G.Adj v (f i))).card ≤ 4 := by
  set S := Finset.univ.filter (fun i : Fin L => G.Adj v (f i))
  by_cases hEmpty : S.Nonempty
  · obtain ⟨x0, hx0⟩ := hEmpty
    have hx0_adj : G.Adj v (f x0) := (Finset.mem_filter.mp hx0).2
    let shift : Fin L → Fin L := fun i => ⟨(i.val + L - x0.val) % L, Nat.mod_lt _ (by omega)⟩
    have hshift_inj : Function.Injective shift := by
      intro i1 i2 hEq
      have hmod : (i1.val + L - x0.val) % L = (i2.val + L - x0.val) % L := congrArg Fin.val hEq
      have h1 : (L - x0.val + i1.val) % L = (L - x0.val + i2.val) % L := by
        have e1 : L - x0.val + i1.val = i1.val + L - x0.val := by omega
        have e2 : L - x0.val + i2.val = i2.val + L - x0.val := by omega
        rw [e1, e2]; exact hmod
      by_cases hx0z : x0.val = 0
      · rw [hx0z, Nat.sub_zero, Nat.add_mod_left, Nat.add_mod_left,
            Nat.mod_eq_of_lt i1.isLt, Nat.mod_eq_of_lt i2.isLt] at h1
        exact Fin.ext h1
      · exact Fin.ext (mod_add_cancel (by omega : L - x0.val < L) i1.isLt i2.isLt h1)
    let T := S.image shift
    have hcard : T.card = S.card := Finset.card_image_of_injective S hshift_inj
    have hT_adj : ∀ t ∈ T, G.Adj v (f ⟨(x0.val + t.val) % L, Nat.mod_lt _ (by omega)⟩) := by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      have heq : (⟨(x0.val + (i.val + L - x0.val) % L) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
        apply Fin.ext; dsimp
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : x0.val + (i.val + L - x0.val) = i.val + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      rw [heq]; exact (Finset.mem_filter.mp hi).2
    have hT_mem : ∀ t ∈ T,
        t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 ∨ t.val = 5 ∨
        t.val = L - 5 ∨ t.val = L - 3 ∨ t.val = L - 2 ∨ t.val = L - 1 := by
      intro t ht
      by_cases ht0 : t.val = 0
      · left; exact ht0
      · right
        have hres := ext_no_odd_arc (by omega) hOdd f hmin hv x0 (by omega) t.isLt hx0_adj (hT_adj t ht)
        rcases Nat.even_or_odd t.val with hEv | hOd
        · rcases hres.2 hEv with hle | heq
          · rcases hEv with ⟨m, hm⟩; rcases hOdd with ⟨k, hk⟩; omega
          · omega
        · rcases hres.1 hOd with hle | heq
          · rcases hOd with ⟨m, hm⟩; omega
          · omega
    -- No two elements of T can be at clockwise distance 4 or 8 (giving forbidden odd cycles L-2 or L-6):
    have hNoDist48 : ∀ t1 ∈ T, ∀ t2 ∈ T,
        (t2.val + L - t1.val) % L ≠ 4 ∧ (t2.val + L - t1.val) % L ≠ 8 := by
      intro t1 ht1 t2 ht2
      set d := (t2.val + L - t1.val) % L
      have hadj1 := hT_adj t1 ht1
      have hadj2 := hT_adj t2 ht2
      have hidx : (⟨((x0.val + t1.val) % L + d) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(x0.val + t2.val) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [d]; rw [Nat.mod_add_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : x0.val + t1.val + (t2.val + L - t1.val) = x0.val + t2.val + L := by omega
        rw [this, Nat.add_mod_right]
      have hadj2' : G.Adj v (f ⟨((x0.val + t1.val) % L + d) % L, Nat.mod_lt _ (by omega)⟩) := by
        rw [hidx]; exact hadj2
      constructor
      · intro hd4
        have hres := (ext_no_odd_arc (by omega) hOdd f hmin hv
          ⟨(x0.val + t1.val) % L, Nat.mod_lt _ (by omega)⟩ (by omega) (by omega) hadj1 hadj2').2 ⟨2, by omega⟩
        omega
      · intro hd8
        have hres := (ext_no_odd_arc (by omega) hOdd f hmin hv
          ⟨(x0.val + t1.val) % L, Nat.mod_lt _ (by omega)⟩ (by omega) (by omega) hadj1 hadj2').2 ⟨4, by omega⟩
        omega
    let p0 : Fin L := ⟨0, by omega⟩
    let K1 : Finset (Fin L) := T.filter (fun t => t.val = 1 ∨ t.val = 5 ∨ t.val = L - 3)
    let K2 : Finset (Fin L) := T.filter (fun t => t.val = 2 ∨ t.val = L - 2)
    let K3 : Finset (Fin L) := T.filter (fun t => t.val = 3 ∨ t.val = L - 5 ∨ t.val = L - 1)
    have hTsub : T ⊆ ({p0} : Finset (Fin L)) ∪ K1 ∪ K2 ∪ K3 := by
      intro t ht
      rcases hT_mem t ht with h | h | h | h | h | h | h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_singleton.mpr (Fin.ext h))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨ht, Or.inl h⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨ht, Or.inl h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inl h⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨ht, Or.inr (Or.inl h)⟩)))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr (Or.inl h)⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨ht, Or.inr (Or.inr h)⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨ht, Or.inr h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr (Or.inr h)⟩)
    have hK1 : K1.card ≤ 1 := by
      rw [Finset.card_le_one]; intro a ha b hb
      have haT := (Finset.mem_filter.mp ha).1
      have hbT := (Finset.mem_filter.mp hb).1
      have h1 := hNoDist48 a haT b hbT
      have h2 := hNoDist48 b hbT a haT
      rcases (Finset.mem_filter.mp ha).2 with ha' | ha' | ha' <;>
        rcases (Finset.mem_filter.mp hb).2 with hb' | hb' | hb'
      · exact Fin.ext (by omega)
      · exfalso; apply h1.1; rw [ha', hb']; rw [(by omega : 5 + L - 1 = 4 + L), Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exfalso; apply h2.1; rw [ha', hb']; rw [(by omega : 1 + L - (L - 3) = 4), Nat.mod_eq_of_lt (by omega)]
      · exfalso; apply h2.1; rw [ha', hb']; rw [(by omega : 5 + L - 1 = 4 + L), Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Fin.ext (by omega)
      · exfalso; apply h2.2; rw [ha', hb']; rw [(by omega : 5 + L - (L - 3) = 8), Nat.mod_eq_of_lt (by omega)]
      · exfalso; apply h1.1; rw [ha', hb']; rw [(by omega : 1 + L - (L - 3) = 4), Nat.mod_eq_of_lt (by omega)]
      · exfalso; apply h1.2; rw [ha', hb']; rw [(by omega : 5 + L - (L - 3) = 8), Nat.mod_eq_of_lt (by omega)]
      · exact Fin.ext (by omega)
    have hK2 : K2.card ≤ 1 := by
      rw [Finset.card_le_one]; intro a ha b hb
      have haT := (Finset.mem_filter.mp ha).1
      have hbT := (Finset.mem_filter.mp hb).1
      have h1 := hNoDist48 a haT b hbT
      have h2 := hNoDist48 b hbT a haT
      rcases (Finset.mem_filter.mp ha).2 with ha' | ha' <;>
        rcases (Finset.mem_filter.mp hb).2 with hb' | hb'
      · exact Fin.ext (by omega)
      · exfalso; apply h2.1; rw [ha', hb']; rw [(by omega : 2 + L - (L - 2) = 4), Nat.mod_eq_of_lt (by omega)]
      · exfalso; apply h1.1; rw [ha', hb']; rw [(by omega : 2 + L - (L - 2) = 4), Nat.mod_eq_of_lt (by omega)]
      · exact Fin.ext (by omega)
    have hK3 : K3.card ≤ 1 := by
      rw [Finset.card_le_one]; intro a ha b hb
      have haT := (Finset.mem_filter.mp ha).1
      have hbT := (Finset.mem_filter.mp hb).1
      have h1 := hNoDist48 a haT b hbT
      have h2 := hNoDist48 b hbT a haT
      rcases (Finset.mem_filter.mp ha).2 with ha' | ha' | ha' <;>
        rcases (Finset.mem_filter.mp hb).2 with hb' | hb' | hb'
      · exact Fin.ext (by omega)
      · exfalso; apply h2.2; rw [ha', hb']; rw [(by omega : 3 + L - (L - 5) = 8), Nat.mod_eq_of_lt (by omega)]
      · exfalso; apply h2.1; rw [ha', hb']; rw [(by omega : 3 + L - (L - 1) = 4), Nat.mod_eq_of_lt (by omega)]
      · exfalso; apply h1.2; rw [ha', hb']; rw [(by omega : 3 + L - (L - 5) = 8), Nat.mod_eq_of_lt (by omega)]
      · exact Fin.ext (by omega)
      · exfalso; apply h1.1; rw [ha', hb']; rw [(by omega : L - 1 + L - (L - 5) = 4 + L), Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exfalso; apply h1.1; rw [ha', hb']; rw [(by omega : 3 + L - (L - 1) = 4), Nat.mod_eq_of_lt (by omega)]
      · exfalso; apply h2.1; rw [ha', hb']; rw [(by omega : L - 1 + L - (L - 5) = 4 + L), Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Fin.ext (by omega)
    have hTle : T.card ≤ 1 + K1.card + K2.card + K3.card := by
      calc T.card ≤ (({p0} : Finset (Fin L)) ∪ K1 ∪ K2 ∪ K3).card := Finset.card_le_card hTsub
        _ ≤ (({p0} : Finset (Fin L)) ∪ K1 ∪ K2).card + K3.card := Finset.card_union_le _ _
        _ ≤ (({p0} : Finset (Fin L)) ∪ K1).card + K2.card + K3.card := by linarith [Finset.card_union_le ({p0} ∪ K1) K2]
        _ ≤ ({p0} : Finset (Fin L)).card + K1.card + K2.card + K3.card := by linarith [Finset.card_union_le {p0} K1]
        _ = 1 + K1.card + K2.card + K3.card := by simp
    omega
  · have h0 : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hEmpty)
    omega

/-- `L = 13`: instant 4-case partition on `10 ∈ T, 11 ∈ T` (zero `fin_cases` timeouts!). -/
lemma ext_deg_min_13 {V : Type*} {G : SimpleGraph V}
    (f : Copy (cycleGraph 13) G)
    (hmin : ∀ c : ℕ, 9 ≤ c → c < 13 → Odd c → ¬ (cycleGraph c ⊑ G))
    {v : V} (hv : v ∉ Set.range f) :
    (Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))).card ≤ 4 := by
  set S := Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))
  by_cases hEmpty : S.Nonempty
  · obtain ⟨x0, hx0⟩ := hEmpty
    let shift : Fin 13 → Fin 13 := fun i => ⟨(i.val + 13 - x0.val) % 13, Nat.mod_lt _ (by omega)⟩
    have hshift_inj : Function.Injective shift := by
      intro i1 i2 hEq
      have hmod : (i1.val + 13 - x0.val) % 13 = (i2.val + 13 - x0.val) % 13 := congrArg Fin.val hEq
      have h1 : (13 - x0.val + i1.val) % 13 = (13 - x0.val + i2.val) % 13 := by
        have e1 : 13 - x0.val + i1.val = i1.val + 13 - x0.val := by omega
        have e2 : 13 - x0.val + i2.val = i2.val + 13 - x0.val := by omega
        rw [e1, e2]; exact hmod
      by_cases hx0z : x0.val = 0
      · rw [hx0z, Nat.sub_zero, Nat.add_mod_left, Nat.add_mod_left,
            Nat.mod_eq_of_lt i1.isLt, Nat.mod_eq_of_lt i2.isLt] at h1
        exact Fin.ext h1
      · exact Fin.ext (mod_add_cancel (by omega : 13 - x0.val < 13) i1.isLt i2.isLt h1)
    let T := S.image shift
    have hcard : T.card = S.card := Finset.card_image_of_injective S hshift_inj
    have hT_adj : ∀ t ∈ T, G.Adj v (f ⟨(x0.val + t.val) % 13, Nat.mod_lt _ (by omega)⟩) := by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      have heq : (⟨(x0.val + (i.val + 13 - x0.val) % 13) % 13, Nat.mod_lt _ (by omega)⟩ : Fin 13) = i := by
        apply Fin.ext; dsimp
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : x0.val + (i.val + 13 - x0.val) = i.val + 13 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      rw [heq]; exact (Finset.mem_filter.mp hi).2
    have hForb : ∀ t1 ∈ T, ∀ t2 ∈ T,
        let d := (t2.val + 13 - t1.val) % 13
        d ≠ 4 ∧ d ≠ 6 ∧ d ≠ 7 ∧ d ≠ 9 := by
      intro t1 ht1 t2 ht2
      set d := (t2.val + 13 - t1.val) % 13
      have hadj1 := hT_adj t1 ht1
      have hadj2 := hT_adj t2 ht2
      have hidx : (⟨((x0.val + t1.val) % 13 + d) % 13, Nat.mod_lt _ (by omega)⟩ : Fin 13) =
          ⟨(x0.val + t2.val) % 13, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [d]; rw [Nat.mod_add_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : x0.val + t1.val + (t2.val + 13 - t1.val) = x0.val + t2.val + 13 := by omega
        rw [this, Nat.add_mod_right]
      have hadj2' : G.Adj v (f ⟨((x0.val + t1.val) % 13 + d) % 13, Nat.mod_lt _ (by omega)⟩) := by
        rw [hidx]; exact hadj2
      have h0 : ¬ (d = 4 ∨ d = 6 ∨ d = 7 ∨ d = 9) := by
        intro hbad
        have hres := ext_no_odd_arc (by omega) ⟨6, rfl⟩ f hmin hv
          ⟨(x0.val + t1.val) % 13, Nat.mod_lt _ (by omega)⟩ (by omega) (by omega) hadj1 hadj2'
        rcases hbad with h | h | h | h
        · have := hres.2 ⟨2, by omega⟩; omega
        · have := hres.2 ⟨3, by omega⟩; omega
        · have := hres.1 ⟨3, by omega⟩; omega
        · have := hres.1 ⟨4, by omega⟩; omega
      tauto
    have h0inT : (0 : Fin 13) ∈ T := by
      refine Finset.mem_image.mpr ⟨x0, hx0, ?_⟩
      apply Fin.ext; dsimp [shift]
      have : x0.val + 13 - x0.val = 13 := by omega
      rw [this]
    have hPair : ∀ a b : Fin 13, ((b.val + 13 - a.val) % 13 = 4 ∨ (b.val + 13 - a.val) % 13 = 6 ∨
        (b.val + 13 - a.val) % 13 = 7 ∨ (b.val + 13 - a.val) % 13 = 9) → (T.filter (fun t => t = a ∨ t = b)).card ≤ 1 := by
      intro a b hab
      rw [Finset.card_le_one]; intro x hx y hy
      have hxT := (Finset.mem_filter.mp hx).1
      have hyT := (Finset.mem_filter.mp hy).1
      have h1 := hForb x hxT y hyT
      have h2 := hForb y hyT x hxT
      rcases (Finset.mem_filter.mp hx).2 with rfl | rfl <;> rcases (Finset.mem_filter.mp hy).2 with rfl | rfl
      · rfl
      · exfalso; omega
      · exfalso; omega
      · rfl
    have hno4 : (4 : Fin 13) ∉ T := fun h => by have := hForb 0 h0inT 4 h; simp at this
    have hno6 : (6 : Fin 13) ∉ T := fun h => by have := hForb 0 h0inT 6 h; simp at this
    have hno7 : (7 : Fin 13) ∉ T := fun h => by have := hForb 0 h0inT 7 h; simp at this
    have hno9 : (9 : Fin 13) ∉ T := fun h => by have := hForb 0 h0inT 9 h; simp at this
    have hT_vals : ∀ t ∈ T, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 5 ∨ t = 8 ∨ t = 10 ∨ t = 11 ∨ t = 12 := by
      intro t ht
      have hlt := t.isLt
      have h4 : t.val ≠ 4 := fun h => hno4 (by convert ht; exact Fin.ext h.symm)
      have h6 : t.val ≠ 6 := fun h => hno6 (by convert ht; exact Fin.ext h.symm)
      have h7 : t.val ≠ 7 := fun h => hno7 (by convert ht; exact Fin.ext h.symm)
      have h9 : t.val ≠ 9 := fun h => hno9 (by convert ht; exact Fin.ext h.symm)
      have : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 ∨ t.val = 5 ∨
             t.val = 8 ∨ t.val = 10 ∨ t.val = 11 ∨ t.val = 12 := by omega
      rcases this with h | h | h | h | h | h | h | h | h <;> simp [Fin.ext_iff, h]
    by_cases h10 : (10 : Fin 13) ∈ T
    · have hno1 : (1 : Fin 13) ∉ T := fun h => by have := hForb 10 h10 1 h; simp at this
      have hno3 : (3 : Fin 13) ∉ T := fun h => by have := hForb 10 h10 3 h; simp at this
      by_cases h11 : (11 : Fin 13) ∈ T
      · have hno2 : (2 : Fin 13) ∉ T := fun h => by have := hForb 11 h11 2 h; simp at this
        have hno5 : (5 : Fin 13) ∉ T := fun h => by have := hForb 11 h11 5 h; simp at this
        have hsub : T ⊆ ({0, 10, 11} : Finset (Fin 13)) ∪ T.filter (fun t => t = 8 ∨ t = 12) := by
          intro t ht
          rcases hT_vals t ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp
          · exact False.elim (hno1 ht)
          · exact False.elim (hno2 ht)
          · exact False.elim (hno3 ht)
          · exact False.elim (hno5 ht)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inl rfl⟩)
          · simp
          · simp
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr rfl⟩)
        have hp := hPair 8 12 (by decide)
        have h3 : ({0, 10, 11} : Finset (Fin 13)).card ≤ 3 := by decide
        have hle := Finset.card_le_card hsub
        have hu := Finset.card_union_le ({0, 10, 11} : Finset (Fin 13)) (T.filter (fun t => t = 8 ∨ t = 12))
        omega
      · have hsub : T ⊆ ({0, 10} : Finset (Fin 13)) ∪ T.filter (fun t => t = 2 ∨ t = 8) ∪ T.filter (fun t => t = 5 ∨ t = 12) := by
          intro t ht
          rcases hT_vals t ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp
          · exact False.elim (hno1 ht)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inl rfl⟩))
          · exact False.elim (hno3 ht)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inl rfl⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr rfl⟩))
          · simp
          · exact False.elim (h11 ht)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr rfl⟩)
        have hp1 := hPair 2 8 (by decide)
        have hp2 := hPair 5 12 (by decide)
        have h2 : ({0, 10} : Finset (Fin 13)).card ≤ 2 := by decide
        have hle := Finset.card_le_card hsub
        have hu1 := Finset.card_union_le (({0, 10} : Finset (Fin 13)) ∪ T.filter (fun t => t = 2 ∨ t = 8)) (T.filter (fun t => t = 5 ∨ t = 12))
        have hu2 := Finset.card_union_le ({0, 10} : Finset (Fin 13)) (T.filter (fun t => t = 2 ∨ t = 8))
        omega
    · by_cases h11 : (11 : Fin 13) ∈ T
      · have hno2 : (2 : Fin 13) ∉ T := fun h => by have := hForb 11 h11 2 h; simp at this
        have hno5 : (5 : Fin 13) ∉ T := fun h => by have := hForb 11 h11 5 h; simp at this
        have hsub : T ⊆ ({0, 11} : Finset (Fin 13)) ∪ T.filter (fun t => t = 1 ∨ t = 8) ∪ T.filter (fun t => t = 3 ∨ t = 12) := by
          intro t ht
          rcases hT_vals t ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inl rfl⟩))
          · exact False.elim (hno2 ht)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inl rfl⟩)
          · exact False.elim (hno5 ht)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr rfl⟩))
          · exact False.elim (h10 ht)
          · simp
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr rfl⟩)
        have hp1 := hPair 1 8 (by decide)
        have hp2 := hPair 3 12 (by decide)
        have h2 : ({0, 11} : Finset (Fin 13)).card ≤ 2 := by decide
        have hle := Finset.card_le_card hsub
        have hu1 := Finset.card_union_le (({0, 11} : Finset (Fin 13)) ∪ T.filter (fun t => t = 1 ∨ t = 8)) (T.filter (fun t => t = 3 ∨ t = 12))
        have hu2 := Finset.card_union_le ({0, 11} : Finset (Fin 13)) (T.filter (fun t => t = 1 ∨ t = 8))
        omega
      · have hsub : T ⊆ ({0} : Finset (Fin 13)) ∪ T.filter (fun t => t = 1 ∨ t = 5) ∪
            T.filter (fun t => t = 2 ∨ t = 8) ∪ T.filter (fun t => t = 3 ∨ t = 12) := by
          intro t ht
          rcases hT_vals t ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inl rfl⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inl rfl⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inl rfl⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr rfl⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr rfl⟩))
          · exact False.elim (h10 ht)
          · exact False.elim (h11 ht)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr rfl⟩)
        have hp1 := hPair 1 5 (by decide)
        have hp2 := hPair 2 8 (by decide)
        have hp3 := hPair 3 12 (by decide)
        have hle := Finset.card_le_card hsub
        have hu1 := Finset.card_union_le (({0} : Finset (Fin 13)) ∪ T.filter (fun t => t = 1 ∨ t = 5) ∪ T.filter (fun t => t = 2 ∨ t = 8)) (T.filter (fun t => t = 3 ∨ t = 12))
        have hu2 := Finset.card_union_le (({0} : Finset (Fin 13)) ∪ T.filter (fun t => t = 1 ∨ t = 5)) (T.filter (fun t => t = 2 ∨ t = 8))
        have hu3 := Finset.card_union_le ({0} : Finset (Fin 13)) (T.filter (fun t => t = 1 ∨ t = 5))
        simp only [Finset.card_singleton] at hu3
        omega
  · have h0 : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hEmpty)
    omega

/-- Unified minimal odd cycle external degree bound: `deg_O(v) <= 4` for ALL `L >= 13`. -/
lemma ext_deg_min_ge13 {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 13 ≤ L) (hOdd : Odd L)
    (f : Copy (cycleGraph L) G)
    (hmin : ∀ c : ℕ, 9 ≤ c → c < L → Odd c → ¬ (cycleGraph c ⊑ G))
    {v : V} (hv : v ∉ Set.range f) :
    (Finset.univ.filter (fun i : Fin L => G.Adj v (f i))).card ≤ 4 := by
  by_cases h13 : L = 13
  · subst h13; exact ext_deg_min_13 f hmin hv
  · have h15 : 15 ≤ L := by rcases hOdd with ⟨k, hk⟩; omega
    exact ext_deg_min_ge15 h15 hOdd f hmin hv

/-- On `C_11`, every external vertex `v ∉ range f` has at most `5` neighbors. -/
lemma ext_deg_C11_le_5 {V : Type*} {G : SimpleGraph V}
    (f : Copy (cycleGraph 11) G) (hno9 : ¬ (cycleGraph 9 ⊑ G))
    {v : V} (hv : v ∉ Set.range f) :
    (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card ≤ 5 := by
  set S := Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))
  have hPair : ∀ i : Fin 11,
      (if i ∈ S then 1 else 0) + (if (⟨(i.val + 4) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S then 1 else 0) ≤ 1 := by
    intro i
    by_cases h1 : i ∈ S
    · by_cases h2 : (⟨(i.val + 4) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S
      · exfalso
        exact hno9 (cycle_of_ext_ccw (by omega) f hv i (by omega) (by omega)
          (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
      · simp [h1, h2]
    · simp [h1]; split_ifs <;> omega
  have hSum : ∑ i : Fin 11,
      ((if i ∈ S then 1 else 0) + (if (⟨(i.val + 4) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S then 1 else 0)) ≤ 11 := by
    calc _ ≤ ∑ _i : Fin 11, 1 := Finset.sum_le_sum (fun i _ => hPair i)
      _ = 11 := by simp
  rw [Finset.sum_add_distrib] at hSum
  let e4 : Fin 11 ≃ Fin 11 :=
    { toFun := fun i => ⟨(i.val + 4) % 11, Nat.mod_lt _ (by omega)⟩
      invFun := fun i => ⟨(i.val + 7) % 11, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i => by
        apply Fin.ext; dsimp; rw [Nat.mod_add_mod]
        have h : i.val + 4 + 7 = i.val + 11 := by omega
        rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun i => by
        apply Fin.ext; dsimp; rw [Nat.mod_add_mod]
        have h : i.val + 7 + 4 = i.val + 11 := by omega
        rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] }
  have hshift := Equiv.sum_comp e4 (fun i : Fin 11 => if i ∈ S then 1 else 0)
  have hS1 : (∑ i : Fin 11, if i ∈ S then 1 else 0) = S.card := by simp
  have hS2 : (∑ i : Fin 11, if (⟨(i.val + 4) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S then 1 else 0) = S.card := by
    rw [← hS1]; exact hshift
  omega

end N9Cyclic


/-!
# Intra-Cycle Edge Bounds for Minimal Odd Cycles at `n = 9`

Proves:
1. `cycle_of_two_chords_disjoint`: chords `(i, i+d)` and `(i+s, i+s+d)` (`2 <= d <= s`, `s + d <= L`)
   produce a cycle of length `L - 2*d + 2`.
2. `cycle_of_two_chords_crossing`: chords `(i, i+d)` and `(i+s, i+s+d)` (`2 <= s < d`, `s + d < L`)
   produce a cycle of length `L - 2*s + 2`.
3. `intra_O_min_ge13`: for every minimal odd cycle `O` of length `L >= 13`,
   `sum_i deg_O(f i) <= 2 * intraBound L` (`27` for `13`, `24` for `15`, `27` for `17`, `L + 6` for `L >= 19`).
4. `intra_O_min_11`: for every `C_9`-free `C_11`, `sum_i deg_O(f i) <= 38` (`e(O) <= 19`).
-/

namespace N9Cyclic

open SimpleGraph Finset
open Classical

/-! ### Section 1: Disjoint and Crossing Two-Chord Cycle Builders -/

lemma cycle_of_two_chords_disjoint {V : Type*} {G : SimpleGraph V} {L d s : ℕ}
    (hL : 5 ≤ L) (hd : 2 ≤ d) (hds : d ≤ s) (hsd : s + d ≤ L) (hm3 : 3 ≤ L - 2 * d + 2)
    (f : Copy (cycleGraph L) G) (i : Fin L)
    (h1 : G.Adj (f i) (f ⟨(i.val + d) % L, Nat.mod_lt _ (by omega)⟩))
    (h2 : G.Adj (f ⟨(i.val + s) % L, Nat.mod_lt _ (by omega)⟩)
                (f ⟨(i.val + (s + d)) % L, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (L - 2 * d + 2) ⊑ G := by
  let off : ℕ → ℕ := fun t =>
    if t = 0 then 0
    else if t ≤ s - d + 1 then d + (t - 1)
    else s + d + (t - (s - d + 2))
  have hoff_lt : ∀ t : Fin (L - 2 * d + 2), off t.val < L := by
    intro t; dsimp [off]; split_ifs <;> omega
  have hoff_inj : ∀ t1 t2 : Fin (L - 2 * d + 2), off t1.val = off t2.val → t1 = t2 := by
    intro t1 t2 hEq; apply Fin.ext; dsimp [off] at hEq
    split_ifs at hEq <;> omega
  let xs : Fin (L - 2 * d + 2) → V := fun t => f ⟨(i.val + off t.val) % L, Nat.mod_lt _ (by omega)⟩
  refine copy_cycleGraph_of_fn hm3 xs ?_ ?_
  · intro t1 t2 hEq
    have hmod : (i.val + off t1.val) % L = (i.val + off t2.val) % L := congrArg Fin.val (f.injective hEq)
    exact hoff_inj t1 t2 (mod_add_cancel i.isLt (hoff_lt t1) (hoff_lt t2) hmod)
  · intro t
    dsimp only [xs]
    by_cases ht0 : t.val = 0
    · have hmod : (t.val + 1) % (L - 2 * d + 2) = 1 := by rw [ht0]; exact Nat.mod_eq_of_lt (by omega)
      have ho0 : off t.val = 0 := by simp [off, ht0]
      have ho1 : off ((t.val + 1) % (L - 2 * d + 2)) = d := by rw [hmod]; simp [off]
      rw [ho0, ho1]
      have heq0 : (⟨(i.val + 0) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
        apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]
      rw [heq0]; exact h1
    · by_cases ht1 : t.val < s - d + 1
      · have hmod : (t.val + 1) % (L - 2 * d + 2) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
        have ho1 : off t.val = d + (t.val - 1) := by dsimp [off]; split_ifs <;> omega
        have ho2 : off ((t.val + 1) % (L - 2 * d + 2)) = d + t.val := by rw [hmod]; dsimp [off]; split_ifs <;> omega
        rw [ho1, ho2]
        have hstep := copy_adj_step (by omega) f ⟨(i.val + (d + (t.val - 1))) % L, Nat.mod_lt _ (by omega)⟩
        have heq : (⟨((i.val + (d + (t.val - 1))) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(i.val + (d + t.val)) % L, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp; rw [mod_add_step_eq]; congr 1; omega
        rw [← heq]; exact hstep
      · by_cases ht2 : t.val = s - d + 1
        · have ho1 : off t.val = s := by dsimp [off]; split_ifs <;> omega
          rw [ho1]
          by_cases hlast : s + d = L
          · have hmod : (t.val + 1) % (L - 2 * d + 2) = 0 := by
              have : t.val + 1 = L - 2 * d + 2 := by omega
              rw [this, Nat.mod_self]
            have ho2 : off ((t.val + 1) % (L - 2 * d + 2)) = 0 := by rw [hmod]; simp [off]
            rw [ho2]
            have heq2 : (⟨(i.val + (s + d)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                ⟨(i.val + 0) % L, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp; rw [hlast, Nat.add_mod_right]
            rw [← heq2]; exact h2
          · have hmod : (t.val + 1) % (L - 2 * d + 2) = s - d + 2 := by
              have : t.val + 1 = s - d + 2 := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            have ho2 : off ((t.val + 1) % (L - 2 * d + 2)) = s + d := by
              rw [hmod]; dsimp [off]; split_ifs <;> omega
            rw [ho2]; exact h2
        · by_cases ht3 : t.val < L - 2 * d + 1
          · have hmod : (t.val + 1) % (L - 2 * d + 2) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
            have ho1 : off t.val = s + d + (t.val - (s - d + 2)) := by dsimp [off]; split_ifs <;> omega
            have ho2 : off ((t.val + 1) % (L - 2 * d + 2)) = s + d + (t.val - (s - d + 2)) + 1 := by
              rw [hmod]; dsimp [off]; split_ifs <;> omega
            rw [ho1, ho2]
            have hstep := copy_adj_step (by omega) f
              ⟨(i.val + (s + d + (t.val - (s - d + 2)))) % L, Nat.mod_lt _ (by omega)⟩
            have heq : (⟨((i.val + (s + d + (t.val - (s - d + 2)))) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                ⟨(i.val + (s + d + (t.val - (s - d + 2)) + 1)) % L, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp; rw [mod_add_step_eq]
            rw [← heq]; exact hstep
          · have ht4 : t.val = L - 2 * d + 1 := by omega
            have hmod : (t.val + 1) % (L - 2 * d + 2) = 0 := by
              have : t.val + 1 = L - 2 * d + 2 := by omega
              rw [this, Nat.mod_self]
            have ho1 : off t.val = L - 1 := by dsimp [off]; split_ifs <;> omega
            have ho2 : off ((t.val + 1) % (L - 2 * d + 2)) = 0 := by rw [hmod]; simp [off]
            rw [ho1, ho2]
            have hstep := copy_adj_step (by omega) f ⟨(i.val + (L - 1)) % L, Nat.mod_lt _ (by omega)⟩
            have heq : (⟨((i.val + (L - 1)) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                ⟨(i.val + 0) % L, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp; rw [mod_add_step_eq]
              have : i.val + (L - 1 + 1) = i.val + L := by omega
              rw [this, Nat.add_mod_right]
            rw [← heq]; exact hstep

lemma cycle_of_two_chords_crossing {V : Type*} {G : SimpleGraph V} {L d s : ℕ}
    (hL : 5 ≤ L) (hs : 2 ≤ s) (hsd : s < d) (hsdL : s + d < L) (hm3 : 3 ≤ L - 2 * s + 2)
    (f : Copy (cycleGraph L) G) (i : Fin L)
    (h1 : G.Adj (f i) (f ⟨(i.val + d) % L, Nat.mod_lt _ (by omega)⟩))
    (h2 : G.Adj (f ⟨(i.val + s) % L, Nat.mod_lt _ (by omega)⟩)
                (f ⟨(i.val + (s + d)) % L, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (L - 2 * s + 2) ⊑ G := by
  let off : ℕ → ℕ := fun t =>
    if t = 0 then 0
    else if t ≤ d - s + 1 then d - (t - 1)
    else s + d + (t - (d - s + 2))
  have hoff_lt : ∀ t : Fin (L - 2 * s + 2), off t.val < L := by
    intro t; dsimp [off]; split_ifs <;> omega
  have hoff_inj : ∀ t1 t2 : Fin (L - 2 * s + 2), off t1.val = off t2.val → t1 = t2 := by
    intro t1 t2 hEq; apply Fin.ext; dsimp [off] at hEq
    split_ifs at hEq <;> omega
  let xs : Fin (L - 2 * s + 2) → V := fun t => f ⟨(i.val + off t.val) % L, Nat.mod_lt _ (by omega)⟩
  refine copy_cycleGraph_of_fn hm3 xs ?_ ?_
  · intro t1 t2 hEq
    have hmod : (i.val + off t1.val) % L = (i.val + off t2.val) % L := congrArg Fin.val (f.injective hEq)
    exact hoff_inj t1 t2 (mod_add_cancel i.isLt (hoff_lt t1) (hoff_lt t2) hmod)
  · intro t
    dsimp only [xs]
    by_cases ht0 : t.val = 0
    · have hmod : (t.val + 1) % (L - 2 * s + 2) = 1 := by rw [ht0]; exact Nat.mod_eq_of_lt (by omega)
      have ho0 : off t.val = 0 := by simp [off, ht0]
      have ho1 : off ((t.val + 1) % (L - 2 * s + 2)) = d := by rw [hmod]; simp [off]
      rw [ho0, ho1]
      have heq0 : (⟨(i.val + 0) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
        apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]
      rw [heq0]; exact h1
    · by_cases ht1 : t.val < d - s + 1
      · have hmod : (t.val + 1) % (L - 2 * s + 2) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
        have ho1 : off t.val = d - (t.val - 1) := by dsimp [off]; split_ifs <;> omega
        have ho2 : off ((t.val + 1) % (L - 2 * s + 2)) = d - t.val := by rw [hmod]; dsimp [off]; split_ifs <;> omega
        rw [ho1, ho2]
        have hstep := copy_adj_step (by omega) f ⟨(i.val + (d - t.val)) % L, Nat.mod_lt _ (by omega)⟩
        have heq : (⟨((i.val + (d - t.val)) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(i.val + (d - (t.val - 1))) % L, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp; rw [mod_add_step_eq]; congr 1; omega
        rw [← heq]; exact hstep.symm
      · by_cases ht2 : t.val = d - s + 1
        · have ho1 : off t.val = s := by dsimp [off]; split_ifs <;> omega
          have hmod : (t.val + 1) % (L - 2 * s + 2) = d - s + 2 := by
            have : t.val + 1 = d - s + 2 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          have ho2 : off ((t.val + 1) % (L - 2 * s + 2)) = s + d := by
            rw [hmod]; dsimp [off]; split_ifs <;> omega
          rw [ho1, ho2]; exact h2
        · by_cases ht3 : t.val < L - 2 * s + 1
          · have hmod : (t.val + 1) % (L - 2 * s + 2) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
            have ho1 : off t.val = s + d + (t.val - (d - s + 2)) := by dsimp [off]; split_ifs <;> omega
            have ho2 : off ((t.val + 1) % (L - 2 * s + 2)) = s + d + (t.val - (d - s + 2)) + 1 := by
              rw [hmod]; dsimp [off]; split_ifs <;> omega
            rw [ho1, ho2]
            have hstep := copy_adj_step (by omega) f
              ⟨(i.val + (s + d + (t.val - (d - s + 2)))) % L, Nat.mod_lt _ (by omega)⟩
            have heq : (⟨((i.val + (s + d + (t.val - (d - s + 2)))) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                ⟨(i.val + (s + d + (t.val - (d - s + 2)) + 1)) % L, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp; rw [mod_add_step_eq]
            rw [← heq]; exact hstep
          · have ht4 : t.val = L - 2 * s + 1 := by omega
            have hmod : (t.val + 1) % (L - 2 * s + 2) = 0 := by
              have : t.val + 1 = L - 2 * s + 2 := by omega
              rw [this, Nat.mod_self]
            have ho1 : off t.val = L - 1 := by dsimp [off]; split_ifs <;> omega
            have ho2 : off ((t.val + 1) % (L - 2 * s + 2)) = 0 := by rw [hmod]; simp [off]
            rw [ho1, ho2]
            have hstep := copy_adj_step (by omega) f ⟨(i.val + (L - 1)) % L, Nat.mod_lt _ (by omega)⟩
            have heq : (⟨((i.val + (L - 1)) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                ⟨(i.val + 0) % L, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp; rw [mod_add_step_eq]
              have : i.val + (L - 1 + 1) = i.val + L := by omega
              rw [this, Nat.add_mod_right]
            rw [← heq]; exact hstep

/-! ### Section 2: Counting Helpers on Cyclic Sets `S ⊆ Fin L` -/

/-- If `S ⊆ Fin L` (`L >= 5`) has no pair at cyclic distance in `[2, L - 2]`, then `|S| <= 2`. -/
lemma card_le_two_of_only_adj {L : ℕ} (hL : 5 ≤ L) (S : Finset (Fin L))
    (hforb : ∀ i ∈ S, ∀ s : ℕ, 2 ≤ s → s ≤ L - 2 →
      (⟨(i.val + s) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∉ S) :
    S.card ≤ 2 := by
  by_cases hE : S.Nonempty
  · obtain ⟨i0, hi0⟩ := hE
    let p1 : Fin L := ⟨(i0.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    let pm : Fin L := ⟨(i0.val + (L - 1)) % L, Nat.mod_lt _ (by omega)⟩
    have hsub : S ⊆ {i0, p1, pm} := by
      intro x hx
      set s := (x.val + L - i0.val) % L
      have hs_lt : s < L := Nat.mod_lt _ (by omega)
      have hx_eq : x = ⟨(i0.val + s) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [s]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : i0.val + (x.val + L - i0.val) = x.val + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
      have hs_not : ¬ (2 ≤ s ∧ s ≤ L - 2) := by
        intro hbad
        exact hforb i0 hi0 s hbad.1 hbad.2 (hx_eq ▸ hx)
      have hcases : s = 0 ∨ s = 1 ∨ s = L - 1 := by omega
      rcases hcases with h0 | h1 | hm
      · exact Finset.mem_insert.mpr (Or.inl (by rw [hx_eq]; apply Fin.ext; simp [h0, Nat.mod_eq_of_lt i0.isLt]))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl (by rw [hx_eq]; apply Fin.ext; simp [p1, h1]))))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by rw [hx_eq]; apply Fin.ext; simp [pm, hm])))))
    -- Also p1 and pm are at distance 2 from each other (pm + 2 = p1), so they cannot BOTH be in S!
    have hnotBoth : ¬ (p1 ∈ S ∧ pm ∈ S) := by
      rintro ⟨hp1, hpm⟩
      have heq : (⟨(pm.val + 2) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = p1 := by
        apply Fin.ext; dsimp [p1, pm]; rw [Nat.mod_add_mod]
        have : i0.val + (L - 1) + 2 = i0.val + 1 + L := by omega
        rw [this, Nat.add_mod_right]
      exact hforb pm hpm 2 (by omega) (by omega) (heq ▸ hp1)
    by_cases hp1 : p1 ∈ S
    · have hpm : pm ∉ S := fun h => hnotBoth ⟨hp1, h⟩
      have hsub2 : S ⊆ {i0, p1} := by
        intro x hx; rcases Finset.mem_insert.mp (hsub hx) with rfl | hx1
        · exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · exact False.elim (hpm (Finset.mem_singleton.mp hx2 ▸ hx))
      exact le_trans (Finset.card_le_card hsub2) (by
        calc ({i0, p1} : Finset (Fin L)).card ≤ ({p1} : Finset (Fin L)).card + 1 := Finset.card_insert_le _ _
          _ = 2 := by simp)
    · have hsub2 : S ⊆ {i0, pm} := by
        intro x hx; rcases Finset.mem_insert.mp (hsub hx) with rfl | hx1
        · exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2
          · exact False.elim (hp1 hx)
          · exact Finset.mem_insert_of_mem hx2
      exact le_trans (Finset.card_le_card hsub2) (by
        calc ({i0, pm} : Finset (Fin L)).card ≤ ({pm} : Finset (Fin L)).card + 1 := Finset.card_insert_le _ _
          _ = 2 := by simp)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hE]; simp

/-- Window double-counting on `Fin L`: if every `w`-window `{i, i+1, ..., i+w-1}` intersects `S`
in at most `b` elements, then `w * S.card <= b * L`. -/
lemma window_double_count {L w b : ℕ} (hL : 1 ≤ L) (S : Finset (Fin L))
    (hwin : ∀ i : Fin L,
      (Finset.univ.filter (fun k : Fin w =>
        (⟨(i.val + k.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ S)).card ≤ b) :
    w * S.card ≤ b * L := by
  have hSumLe : ∑ i : Fin L,
      (Finset.univ.filter (fun k : Fin w =>
        (⟨(i.val + k.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ S)).card ≤ b * L := by
    calc _ ≤ ∑ _i : Fin L, b := Finset.sum_le_sum (fun i _ => hwin i)
      _ = b * L := by simp [Nat.mul_comm]
  have hEach : ∀ k : Fin w,
      ∑ i : Fin L, (if (⟨(i.val + k.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ S then 1 else 0) = S.card := by
    intro k
    let ek : Fin L ≃ Fin L :=
      { toFun := fun i => ⟨(i.val + k.val) % L, Nat.mod_lt _ (by omega)⟩
        invFun := fun i => ⟨(i.val + L - k.val % L) % L, Nat.mod_lt _ (by omega)⟩
        left_inv := fun i => by
          apply Fin.ext; dsimp
          have h1 : (i.val + k.val) % L + L - k.val % L = ((0 + (i.val + k.val)) % L + L - (0 + k.val) % L) := by simp
          rw [h1, mod_sub_shift_eq (by omega : 0 < L)]
          have hkdiv : k.val = L * (k.val / L) + k.val % L := (Nat.div_add_mod k.val L).symm
          have hk : k.val % L < L := Nat.mod_lt _ (by omega)
          have h3 : i.val + k.val + L - k.val % L = i.val + L * (k.val / L) + L := by omega
          rw [h3, Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
        right_inv := fun i => by
          apply Fin.ext; dsimp
          rw [Nat.mod_add_mod]
          have hkdiv : k.val = L * (k.val / L) + k.val % L := (Nat.div_add_mod k.val L).symm
          have hk : k.val % L < L := Nat.mod_lt _ (by omega)
          have h3 : i.val + L - k.val % L + k.val = i.val + L * (k.val / L) + L := by omega
          rw [h3, Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt] }
    have hbi := Equiv.sum_comp ek (fun i : Fin L => if i ∈ S then 1 else 0)
    simpa [ek] using hbi
  have hSwap : ∑ i : Fin L,
      (Finset.univ.filter (fun k : Fin w =>
        (⟨(i.val + k.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ S)).card = w * S.card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun k _ => hEach k)]
    simp [Finset.card_univ, Fintype.card_fin]
  rw [hSwap] at hSumLe
  exact hSumLe

/-! ### Section 3: Minimal Odd Cycle Intra-Edge Bound for ALL `L >= 13` -/



/-- Every chord of a minimal odd cycle `L >= 13` (no odd cycle in `[9, L)`) has cyclic distance
in `{1, 2, 4, 6}` (or complementary `{L-6, L-4, L-2, L-1}`). -/
lemma min_odd_cycle_allowed_step {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 13 ≤ L) (hOdd : Odd L)
    (f : Copy (cycleGraph L) G)
    (hmin : ∀ c : ℕ, 9 ≤ c → c < L → Odd c → ¬ (cycleGraph c ⊑ G))
    (i : Fin L) {a : ℕ} (ha1 : 1 ≤ a) (haL : a < L)
    (hadj : G.Adj (f i) (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩)) :
    a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 6 ∨ a = L - 6 ∨ a = L - 4 ∨ a = L - 2 ∨ a = L - 1 := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h1, h2, h4, h6, hm6, hm4, hm2, hm1⟩
  rcases Nat.even_or_odd a with hEv | hOd
  · -- a is even: a + 1 is odd! If a >= 8 and a <= L - 3 then a + 1 in [9, L-2], forbidden!
    rcases hEv with ⟨m, hm⟩
    rcases hOdd with ⟨k, hk⟩
    have ha8 : 8 ≤ a := by omega
    have haLt : a + 1 < L := by omega
    exact hmin (a + 1) (by omega) haLt ⟨m, by omega⟩ (cycle_of_chord_cw (by omega) f i (by omega) haL hadj)
  · -- a is odd: L - a + 1 is odd! Since a >= 3 and a <= L - 8 (Wait: if a >= L - 7, then L - a <= 7 is even, so a = L-2,L-4,L-6 excluded => a <= L - 8!)
    rcases hOd with ⟨m, hm⟩
    rcases hOdd with ⟨k, hk⟩
    have ha3 : 3 ≤ a := by omega
    have hLa : 9 ≤ L - a + 1 := by omega
    have hLaLt : L - a + 1 < L := by omega
    exact hmin (L - a + 1) hLa hLaLt ⟨k - m, by omega⟩ (cycle_of_chord_ccw (by omega) f i (by omega) (by omega) hadj)

/-- Helper: decompose `sum_i deg_O(f i)` into cycle edges + `2 * (# chords of len d)` for allowed `d`. -/
lemma deg_sum_cycle_decomp {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 13 ≤ L) (hOdd : Odd L)
    (f : Copy (cycleGraph L) G)
    (hmin : ∀ c : ℕ, 9 ≤ c → c < L → Odd c → ¬ (cycleGraph c ⊑ G)) :
    ∑ i : Fin L, (Finset.univ.filter (fun j : Fin L => G.Adj (f i) (f j))).card ≤
      2 * L +
      2 * (Finset.univ.filter (fun i : Fin L => G.Adj (f i) (f ⟨(i.val + 2) % L, Nat.mod_lt _ (by omega)⟩))).card +
      2 * (Finset.univ.filter (fun i : Fin L => G.Adj (f i) (f ⟨(i.val + 4) % L, Nat.mod_lt _ (by omega)⟩))).card +
      2 * (Finset.univ.filter (fun i : Fin L => G.Adj (f i) (f ⟨(i.val + 6) % L, Nat.mod_lt _ (by omega)⟩))).card := by
  let shiftBy (d : ℕ) : Fin L → Fin L := fun i => ⟨(i.val + d) % L, Nat.mod_lt _ (by omega)⟩
  have hRow : ∀ i : Fin L,
      (Finset.univ.filter (fun j : Fin L => G.Adj (f i) (f j))).card ≤
      2 +
      (if G.Adj (f i) (f (shiftBy 2 i)) then 1 else 0) +
      (if G.Adj (f i) (f (shiftBy (L - 2) i)) then 1 else 0) +
      (if G.Adj (f i) (f (shiftBy 4 i)) then 1 else 0) +
      (if G.Adj (f i) (f (shiftBy (L - 4) i)) then 1 else 0) +
      (if G.Adj (f i) (f (shiftBy 6 i)) then 1 else 0) +
      (if G.Adj (f i) (f (shiftBy (L - 6) i)) then 1 else 0) := by
    intro i
    let Ni := Finset.univ.filter (fun j : Fin L => G.Adj (f i) (f j))
    let opt (d : ℕ) : Finset (Fin L) := if G.Adj (f i) (f (shiftBy d i)) then {shiftBy d i} else ∅
    have hsub : Ni ⊆ {shiftBy 1 i, shiftBy (L - 1) i} ∪ opt 2 ∪ opt (L - 2) ∪ opt 4 ∪ opt (L - 4) ∪ opt 6 ∪ opt (L - 6) := by
      intro j hj
      have hadj : G.Adj (f i) (f j) := (Finset.mem_filter.mp hj).2
      have hne : i ≠ j := fun h => G.ne_of_adj hadj (congrArg f h)
      set a := (j.val + L - i.val) % L
      have ha_lt : a < L := Nat.mod_lt _ (by omega)
      have hj_eq : j = shiftBy a i := by
        apply Fin.ext; dsimp [shiftBy, a]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : i.val + (j.val + L - i.val) = j.val + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      have ha1 : 1 ≤ a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        apply hne; rw [hj_eq]; apply Fin.ext; simp [shiftBy, ha0, Nat.mod_eq_of_lt i.isLt]
      have hadj' : G.Adj (f i) (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩) := hj_eq ▸ hadj
      rcases min_odd_cycle_allowed_step hL hOdd f hmin i ha1 ha_lt hadj' with
        h | h | h | h | h | h | h | h
      · rw [hj_eq, h]; simp
      · rw [hj_eq, h]; simp [opt, show G.Adj (f i) (f (shiftBy 2 i)) from h ▸ hadj']
      · rw [hj_eq, h]; simp [opt, show G.Adj (f i) (f (shiftBy 4 i)) from h ▸ hadj']
      · rw [hj_eq, h]; simp [opt, show G.Adj (f i) (f (shiftBy 6 i)) from h ▸ hadj']
      · rw [hj_eq, h]; simp [opt, show G.Adj (f i) (f (shiftBy (L - 6) i)) from h ▸ hadj']
      · rw [hj_eq, h]; simp [opt, show G.Adj (f i) (f (shiftBy (L - 4) i)) from h ▸ hadj']
      · rw [hj_eq, h]; simp [opt, show G.Adj (f i) (f (shiftBy (L - 2) i)) from h ▸ hadj']
      · rw [hj_eq, h]; simp
    have hopt_card : ∀ d, (opt d).card = if G.Adj (f i) (f (shiftBy d i)) then 1 else 0 := by
      intro d; dsimp [opt]; split_ifs <;> simp
    have h2card : ({shiftBy 1 i, shiftBy (L - 1) i} : Finset (Fin L)).card ≤ 2 := by
      calc _ ≤ ({shiftBy (L - 1) i} : Finset (Fin L)).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    have hle := Finset.card_le_card hsub
    have u6 := Finset.card_union_le ({shiftBy 1 i, shiftBy (L - 1) i} ∪ opt 2 ∪ opt (L - 2) ∪ opt 4 ∪ opt (L - 4) ∪ opt 6) (opt (L - 6))
    have u5 := Finset.card_union_le ({shiftBy 1 i, shiftBy (L - 1) i} ∪ opt 2 ∪ opt (L - 2) ∪ opt 4 ∪ opt (L - 4)) (opt 6)
    have u4 := Finset.card_union_le ({shiftBy 1 i, shiftBy (L - 1) i} ∪ opt 2 ∪ opt (L - 2) ∪ opt 4) (opt (L - 4))
    have u3 := Finset.card_union_le ({shiftBy 1 i, shiftBy (L - 1) i} ∪ opt 2 ∪ opt (L - 2)) (opt 4)
    have u2 := Finset.card_union_le ({shiftBy 1 i, shiftBy (L - 1) i} ∪ opt 2) (opt (L - 2))
    have u1 := Finset.card_union_le ({shiftBy 1 i, shiftBy (L - 1) i}) (opt 2)
    simp only [hopt_card] at u1 u2 u3 u4 u5 u6
    change Ni.card ≤ _; omega
  -- Sum hRow over i ∈ Fin L, and equate ∑ (L - d) with ∑ d by bijection i ↦ i + (L - d)!
  have hSymSum : ∀ d : ℕ, d < L →
      (∑ i : Fin L, if G.Adj (f i) (f (shiftBy (L - d) i)) then 1 else 0) =
      (Finset.univ.filter (fun i : Fin L => G.Adj (f i) (f (shiftBy d i)))).card := by
    intro d hd
    let e : Fin L ≃ Fin L :=
      { toFun := fun i => shiftBy (L - d) i
        invFun := fun i => shiftBy d i
        left_inv := fun i => by
          apply Fin.ext; dsimp [shiftBy]; rw [Nat.mod_add_mod]
          have : i.val + (L - d) + d = i.val + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        right_inv := fun i => by
          apply Fin.ext; dsimp [shiftBy]; rw [Nat.mod_add_mod]
          have : i.val + d + (L - d) = i.val + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] }
    have hbi := Equiv.sum_comp e (fun i : Fin L => if G.Adj (f i) (f (shiftBy d i)) then 1 else 0)
    rw [Finset.card_filter, ← hbi]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hback : shiftBy d (shiftBy (L - d) i) = i := e.left_inv i
    simp [e, hback, SimpleGraph.adj_comm]
  have hTot := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hRow i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hTot
  rw [hSymSum 2 (by omega), hSymSum 4 (by omega), hSymSum 6 (by omega)] at hTot
  simp only [← Finset.card_filter] at hTot
  dsimp only [shiftBy] at hTot
  omega

/-- Minimal odd cycle intra-edge bound for ALL `L >= 13`! -/
lemma intra_O_min_ge13 {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 13 ≤ L) (hOdd : Odd L)
    (f : Copy (cycleGraph L) G)
    (hmin : ∀ c : ℕ, 9 ≤ c → c < L → Odd c → ¬ (cycleGraph c ⊑ G)) :
    ∑ i : Fin L, (Finset.univ.filter (fun j : Fin L => G.Adj (f i) (f j))).card ≤ 2 * (fun (L : ℕ) => if L = 11 then 19 else if L = 13 then 27 else if L = 15 then 24 else if L = 17 then 27 else L + 6) L := by
  have hdec := deg_sum_cycle_decomp hL hOdd f hmin
  let S2 := Finset.univ.filter (fun i : Fin L => G.Adj (f i) (f ⟨(i.val + 2) % L, Nat.mod_lt _ (by omega)⟩))
  let S4 := Finset.univ.filter (fun i : Fin L => G.Adj (f i) (f ⟨(i.val + 4) % L, Nat.mod_lt _ (by omega)⟩))
  let S6 := Finset.univ.filter (fun i : Fin L => G.Adj (f i) (f ⟨(i.val + 6) % L, Nat.mod_lt _ (by omega)⟩))
  change ∑ i : Fin L, (Finset.univ.filter (fun j : Fin L => G.Adj (f i) (f j))).card ≤ 2 * L + 2 * S2.card + 2 * S4.card + 2 * S6.card at hdec
  -- 1. S2.card <= 2 for ALL L >= 13 (disjoint len-2 chords give odd cycle L - 2 >= 11):
  have hS2 : S2.card ≤ 2 := by
    apply card_le_two_of_only_adj (by omega) S2
    intro i hi s hs2 hsL hi2
    have h1 := (Finset.mem_filter.mp hi).2
    have h2_raw := (Finset.mem_filter.mp hi2).2
    have h2 : G.Adj (f ⟨(i.val + s) % L, Nat.mod_lt _ (by omega)⟩)
                    (f ⟨(i.val + (s + 2)) % L, Nat.mod_lt _ (by omega)⟩) := by
      have heq : (⟨((i.val + s) % L + 2) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(i.val + (s + 2)) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [← heq]; exact h2_raw
    have hcOdd : Odd (L - 2 * 2 + 2) := by rcases hOdd with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
    exact hmin (L - 2 * 2 + 2) (by omega) (by omega) hcOdd
      (cycle_of_two_chords_disjoint (by omega) (by omega) hs2 (by omega) (by omega) f i h1 h2)
  -- Helper: crossing conflict for d ∈ {4, 6} and s ∈ [2, d-1] when L - 2*s + 2 >= 9:
  have hCrossForb : ∀ (d s : ℕ) (S : Finset (Fin L)),
      S = Finset.univ.filter (fun i : Fin L => G.Adj (f i) (f ⟨(i.val + d) % L, Nat.mod_lt _ (by omega)⟩)) →
      2 ≤ s → s < d → s + d < L → 9 ≤ L - 2 * s + 2 →
      ∀ i ∈ S, (⟨(i.val + s) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∉ S := by
    intro d s S hSeq hs2 hsd hsdL h9 i hi hi2
    rw [hSeq] at hi hi2
    have h1 := (Finset.mem_filter.mp hi).2
    have h2_raw := (Finset.mem_filter.mp hi2).2
    have h2 : G.Adj (f ⟨(i.val + s) % L, Nat.mod_lt _ (by omega)⟩)
                    (f ⟨(i.val + (s + d)) % L, Nat.mod_lt _ (by omega)⟩) := by
      have heq : (⟨((i.val + s) % L + d) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(i.val + (s + d)) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [← heq]; exact h2_raw
    have hcOdd : Odd (L - 2 * s + 2) := by rcases hOdd with ⟨k, hk⟩; exact ⟨k + 1 - s, by omega⟩
    exact hmin (L - 2 * s + 2) h9 (by omega) hcOdd
      (cycle_of_two_chords_crossing (by omega) hs2 hsd hsdL (by omega) f i h1 h2)
  -- Helper: disjoint conflict for d ∈ {4, 6} and d <= s <= L - d when L - 2*d + 2 >= 9:
  have hDisjForb : ∀ (d s : ℕ) (S : Finset (Fin L)),
      S = Finset.univ.filter (fun i : Fin L => G.Adj (f i) (f ⟨(i.val + d) % L, Nat.mod_lt _ (by omega)⟩)) →
      2 ≤ d → d ≤ s → s + d ≤ L → 9 ≤ L - 2 * d + 2 →
      ∀ i ∈ S, (⟨(i.val + s) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∉ S := by
    intro d s S hSeq hd2 hds hsdL h9 i hi hi2
    rw [hSeq] at hi hi2
    have h1 := (Finset.mem_filter.mp hi).2
    have h2_raw := (Finset.mem_filter.mp hi2).2
    have h2 : G.Adj (f ⟨(i.val + s) % L, Nat.mod_lt _ (by omega)⟩)
                    (f ⟨(i.val + (s + d)) % L, Nat.mod_lt _ (by omega)⟩) := by
      have heq : (⟨((i.val + s) % L + d) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(i.val + (s + d)) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [← heq]; exact h2_raw
    have hcOdd : Odd (L - 2 * d + 2) := by rcases hOdd with ⟨k, hk⟩; exact ⟨k + 1 - d, by omega⟩
    exact hmin (L - 2 * d + 2) h9 (by omega) hcOdd
      (cycle_of_two_chords_disjoint (by omega) hd2 hds hsdL (by omega) f i h1 h2)
  -- Helper: if S avoids cyclic steps 2, 3, ..., w - 1 (where w <= L), then every w-window has <= 2 elems!
  have hWinLe2 : ∀ (w : ℕ) (S : Finset (Fin L)), 2 ≤ w →
      (∀ s : ℕ, 2 ≤ s → s < w → ∀ i ∈ S, (⟨(i.val + s) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∉ S) →
      w * S.card ≤ 2 * L := by
    intro w S hw hnoS
    apply window_double_count (by omega) S
    intro i
    let W := Finset.univ.filter (fun k : Fin w => (⟨(i.val + k.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ S)
    by_cases hE : W.Nonempty
    · let kmin := W.min' hE
      have hkmin : kmin ∈ W := Finset.min'_mem W hE
      have hkminS : (⟨(i.val + kmin.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ S :=
        (Finset.mem_filter.mp hkmin).2
      have hsub : W ⊆ {kmin, ⟨min (kmin.val + 1) (w - 1), by omega⟩} := by
        intro k hk
        have hle : kmin ≤ k := Finset.min'_le W k hk
        have hkS : (⟨(i.val + k.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ S :=
          (Finset.mem_filter.mp hk).2
        by_cases h0 : k.val = kmin.val
        · exact (Fin.ext h0).symm ▸ Finset.mem_insert_self _ _
        · by_cases h1 : k.val = kmin.val + 1
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext (by dsimp; omega)))
          · exfalso
            set s := k.val - kmin.val
            have hs2 : 2 ≤ s := by omega
            have hsw : s < w := by omega
            have heq : (⟨((i.val + kmin.val) % L + s) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                ⟨(i.val + k.val) % L, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp [s]; rw [Nat.mod_add_mod]; congr 1; omega
            exact hnoS s hs2 hsw _ hkminS (heq ▸ hkS)
      exact le_trans (Finset.card_le_card hsub) (by
        calc _ ≤ ({(⟨min (kmin.val + 1) (w - 1), by omega⟩ : Fin w)} : Finset (Fin w)).card + 1 := Finset.card_insert_le _ _
          _ = 2 := by simp)
    · change W.card ≤ 2; rw [Finset.not_nonempty_iff_eq_empty.mp hE]; simp
  -- Case split on L = 13, 15, 17, >= 19!
  by_cases h13 : L = 13
  · have h4 : 4 * S4.card ≤ 2 * L := hWinLe2 4 S4 (by omega) (fun s hs2 hs4 =>
      hCrossForb 4 s S4 rfl hs2 (by omega) (by omega) (by omega))
    have h6 : 4 * S6.card ≤ 2 * L := hWinLe2 4 S6 (by omega) (fun s hs2 hs4 =>
      hCrossForb 6 s S6 rfl hs2 (by omega) (by omega) (by omega))
    dsimp only; simp [h13]; omega
  · -- For L >= 15, S4.card <= 2 (since s=2,3 crossing + s in [4, L-4] disjoint + s=L-3,L-2 symmetric crossing!):
    have hL15 : 15 ≤ L := by rcases hOdd with ⟨k, hk⟩; omega
    have hS4 : S4.card ≤ 2 := by
      apply card_le_two_of_only_adj (by omega) S4
      intro i hi s hs2 hsL hi2
      by_cases hlt4 : s < 4
      · exact hCrossForb 4 s S4 rfl hs2 hlt4 (by omega) (by omega) i hi hi2
      · by_cases hle : s + 4 ≤ L
        · exact hDisjForb 4 s S4 rfl (by omega) (by omega) hle (by omega) i hi hi2
        · -- s ∈ {L - 3, L - 2}: symmetric crossing from i2 with step L - s ∈ {2, 3}!
          have heq : (⟨(((i.val + s) % L) + (L - s)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
            apply Fin.ext; dsimp; rw [Nat.mod_add_mod]
            have : i.val + s + (L - s) = i.val + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          exact hCrossForb 4 (L - s) S4 rfl (by omega) (by omega) (by omega) (by omega) _ hi2 (heq.symm ▸ hi)
    by_cases h15 : L = 15
    · -- For L = 15: s=2,3,4 forbidden on S6 => 3-clique {0, 2, 4} (or 5-window has <= 2? Wait: 5*c6 <= 30 => c6<=6; use {0, 2, 4} 3-clique => 3*c6 <= 15 => c6 <= 5!)
      have h3cl : 3 * S6.card ≤ 1 * L := by
        -- Sum over i ∈ Fin L of |{k ∈ {0, 2, 4} : i + k ∈ S6}| <= 1!
        have hAt1 : ∀ i : Fin L,
            (if i ∈ S6 then 1 else 0) +
            (if (⟨(i.val + 2) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ S6 then 1 else 0) +
            (if (⟨(i.val + 4) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ S6 then 1 else 0) ≤ 1 := by
          intro i
          by_cases a0 : i ∈ S6
          · have a2 : (⟨(i.val + 2) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∉ S6 :=
              hCrossForb 6 2 S6 rfl (by omega) (by omega) (by omega) (by omega) i a0
            have a4 : (⟨(i.val + 4) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∉ S6 :=
              hCrossForb 6 4 S6 rfl (by omega) (by omega) (by omega) (by omega) i a0
            simp [a0, a2, a4]
          · by_cases a2 : (⟨(i.val + 2) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ S6
            · have a4 : (⟨(i.val + 4) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∉ S6 := by
                have heq : (⟨(((i.val + 2) % L) + 2) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                    ⟨(i.val + 4) % L, Nat.mod_lt _ (by omega)⟩ := by
                  apply Fin.ext; dsimp; rw [Nat.mod_add_mod]
                rw [← heq]
                exact hCrossForb 6 2 S6 rfl (by omega) (by omega) (by omega) (by omega) _ a2
              simp [a0, a2, a4]
            · simp [a0, a2]; split_ifs <;> omega
        have hSum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hAt1 i)
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hSum
        have hsh : ∀ d : ℕ, d < L →
            (∑ i : Fin L, if (⟨(i.val + d) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ S6 then 1 else 0) = S6.card := by
          intro d hd
          let e : Fin L ≃ Fin L :=
            { toFun := fun i => ⟨(i.val + d) % L, Nat.mod_lt _ (by omega)⟩
              invFun := fun i => ⟨(i.val + (L - d)) % L, Nat.mod_lt _ (by omega)⟩
              left_inv := fun i => by apply Fin.ext; dsimp; rw [Nat.mod_add_mod, (by omega : i.val + d + (L - d) = i.val + L), Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
              right_inv := fun i => by apply Fin.ext; dsimp; rw [Nat.mod_add_mod, (by omega : i.val + (L - d) + d = i.val + L), Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] }
          have hbi := Equiv.sum_comp e (fun i : Fin L => if i ∈ S6 then 1 else 0)
          simpa [e] using hbi
        have h0 : (∑ i : Fin L, if i ∈ S6 then 1 else 0) = S6.card := by simp
        rw [h0, hsh 2 (by omega), hsh 4 (by omega)] at hSum
        omega
      dsimp only; simp [h15]; omega
    · by_cases h17 : L = 17
      · have h6 : 6 * S6.card ≤ 2 * L := hWinLe2 6 S6 (by omega) (fun s hs2 hs6 =>
          hCrossForb 6 s S6 rfl hs2 (by omega) (by omega) (by omega))
        dsimp only; simp [h17]; omega
      · -- For L >= 19: S6.card <= 2!
        have hL19 : 19 ≤ L := by rcases hOdd with ⟨k, hk⟩; omega
        have hS6 : S6.card ≤ 2 := by
          apply card_le_two_of_only_adj (by omega) S6
          intro i hi s hs2 hsL hi2
          by_cases hlt6 : s < 6
          · exact hCrossForb 6 s S6 rfl hs2 hlt6 (by omega) (by omega) i hi hi2
          · by_cases hle : s + 6 ≤ L
            · exact hDisjForb 6 s S6 rfl (by omega) (by omega) hle (by omega) i hi hi2
            · have heq : (⟨(((i.val + s) % L) + (L - s)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
                apply Fin.ext; dsimp; rw [Nat.mod_add_mod]
                have : i.val + s + (L - s) = i.val + L := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
              exact hCrossForb 6 (L - s) S6 rfl (by omega) (by omega) (by omega) (by omega) _ hi2 (heq.symm ▸ hi)
        dsimp only; simp [show L ≠ 11 by omega, h13, h15, h17]; omega

end N9Cyclic


/-!
# Case `r_o = 1, L_1 >= 13` (`H2.R1.H3.R1.H4`)

Complete assembly of `r_o = 1, L_1 >= 13` given:
- `H1`: Bipartite `AsymDFLY` bound on `C_13` (`14 <= |B| <= 20`),
- `H2`: Block-cut DP bounds & 4-way structural split (`BlockDP`),
- `H3`: Odd-Ear Parity Miracle (`OddEarN9`).
-/

namespace N9Case1Lge13

open SimpleGraph Finset N9Cyclic
open Classical

/-! ### Section 1: Additional Cayley Clique Cross Bounds (`C_10/12 x C_13`, `C_{10..18} x C_15`) -/

lemma disj_range_of_ne {V : Type*} {K L : ℕ} {f : Fin K → V} {g : Fin L → V}
    (h : ∀ a b, f a ≠ g b) : Disjoint (Set.range f) (Set.range g) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  exact h a b hb.symm

lemma sum_cross_eq_card_prod {V : Type*} {G : SimpleGraph V} {K L : ℕ}
    (f : Fin K → V) (g : Fin L → V) :
    ∑ a : Fin K, (Finset.univ.filter (fun b : Fin L => G.Adj (f a) (g b))).card =
      (Finset.univ.filter (fun p : Fin K × Fin L => G.Adj (f p.1) (g p.2))).card := by
  simp only [Finset.card_filter]
  rw [← Fintype.sum_prod_type']

lemma cross_C10_C13 {V : Type*} {G : SimpleGraph V}
    (f : Copy (cycleGraph 10) G) (g : Copy (cycleGraph 13) G)
    (hdisj : ∀ a b, f a ≠ g b)
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno11 : ¬ (cycleGraph 11 ⊑ G)) :
    ∑ a : Fin 10, (Finset.univ.filter (fun b : Fin 13 => G.Adj (f a) (g b))).card ≤ 32 := by
  rw [sum_cross_eq_card_prod]
  have h := cayley_clique_bound (by omega) (by omega) f g (disj_range_of_ne hdisj) [9, 11]
    (by intro c hc; simp at hc; rcases hc with rfl | rfl; exact hno9; exact hno11)
    [(0, 0), (0, 4), (2, 5), (2, 12)] (by decide)
  dsimp at h; omega

lemma cross_C12_C13 {V : Type*} {G : SimpleGraph V}
    (f : Copy (cycleGraph 12) G) (g : Copy (cycleGraph 13) G)
    (hdisj : ∀ a b, f a ≠ g b)
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno11 : ¬ (cycleGraph 11 ⊑ G)) :
    ∑ a : Fin 12, (Finset.univ.filter (fun b : Fin 13 => G.Adj (f a) (g b))).card ≤ 39 := by
  rw [sum_cross_eq_card_prod]
  have h := cayley_clique_bound (by omega) (by omega) f g (disj_range_of_ne hdisj) [9, 11]
    (by intro c hc; simp at hc; rcases hc with rfl | rfl; exact hno9; exact hno11)
    [(0, 0), (0, 4), (3, 0), (3, 4)] (by decide)
  dsimp at h; omega

lemma cross_C10_C15 {V : Type*} {G : SimpleGraph V}
    (f : Copy (cycleGraph 10) G) (g : Copy (cycleGraph 15) G)
    (hdisj : ∀ a b, f a ≠ g b)
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno11 : ¬ (cycleGraph 11 ⊑ G)) (hno13 : ¬ (cycleGraph 13 ⊑ G)) :
    ∑ a : Fin 10, (Finset.univ.filter (fun b : Fin 15 => G.Adj (f a) (g b))).card ≤ 30 := by
  rw [sum_cross_eq_card_prod]
  have h := cayley_clique_bound (by omega) (by omega) f g (disj_range_of_ne hdisj) [9, 11, 13]
    (by intro c hc; simp at hc; rcases hc with rfl | rfl | rfl; exact hno9; exact hno11; exact hno13)
    [(0, 0), (0, 4), (0, 8), (5, 2), (5, 6)] (by decide)
  dsimp at h; omega

lemma cross_C12_C15 {V : Type*} {G : SimpleGraph V}
    (f : Copy (cycleGraph 12) G) (g : Copy (cycleGraph 15) G)
    (hdisj : ∀ a b, f a ≠ g b)
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno11 : ¬ (cycleGraph 11 ⊑ G)) (hno13 : ¬ (cycleGraph 13 ⊑ G)) :
    ∑ a : Fin 12, (Finset.univ.filter (fun b : Fin 15 => G.Adj (f a) (g b))).card ≤ 36 := by
  rw [sum_cross_eq_card_prod]
  have h := cayley_clique_bound (by omega) (by omega) f g (disj_range_of_ne hdisj) [9, 11, 13]
    (by intro c hc; simp at hc; rcases hc with rfl | rfl | rfl; exact hno9; exact hno11; exact hno13)
    [(0, 0), (0, 4), (0, 8), (5, 2), (5, 6)] (by decide)
  dsimp at h; omega

lemma cross_C14_C15 {V : Type*} {G : SimpleGraph V}
    (f : Copy (cycleGraph 14) G) (g : Copy (cycleGraph 15) G)
    (hdisj : ∀ a b, f a ≠ g b)
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno11 : ¬ (cycleGraph 11 ⊑ G)) (hno13 : ¬ (cycleGraph 13 ⊑ G)) :
    ∑ a : Fin 14, (Finset.univ.filter (fun b : Fin 15 => G.Adj (f a) (g b))).card ≤ 42 := by
  rw [sum_cross_eq_card_prod]
  have h := cayley_clique_bound (by omega) (by omega) f g (disj_range_of_ne hdisj) [9, 11, 13]
    (by intro c hc; simp at hc; rcases hc with rfl | rfl | rfl; exact hno9; exact hno11; exact hno13)
    [(0, 0), (0, 4), (0, 8), (5, 2), (5, 6)] (by decide)
  dsimp at h; omega

lemma cross_C16_C15 {V : Type*} {G : SimpleGraph V}
    (f : Copy (cycleGraph 16) G) (g : Copy (cycleGraph 15) G)
    (hdisj : ∀ a b, f a ≠ g b)
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno11 : ¬ (cycleGraph 11 ⊑ G)) (hno13 : ¬ (cycleGraph 13 ⊑ G)) :
    ∑ a : Fin 16, (Finset.univ.filter (fun b : Fin 15 => G.Adj (f a) (g b))).card ≤ 48 := by
  rw [sum_cross_eq_card_prod]
  have h := cayley_clique_bound (by omega) (by omega) f g (disj_range_of_ne hdisj) [9, 11, 13]
    (by intro c hc; simp at hc; rcases hc with rfl | rfl | rfl; exact hno9; exact hno11; exact hno13)
    [(0, 0), (0, 4), (0, 8), (5, 2), (5, 6)] (by decide)
  dsimp at h; omega

lemma cross_C18_C15 {V : Type*} {G : SimpleGraph V}
    (f : Copy (cycleGraph 18) G) (g : Copy (cycleGraph 15) G)
    (hdisj : ∀ a b, f a ≠ g b)
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno11 : ¬ (cycleGraph 11 ⊑ G)) (hno13 : ¬ (cycleGraph 13 ⊑ G)) :
    ∑ a : Fin 18, (Finset.univ.filter (fun b : Fin 15 => G.Adj (f a) (g b))).card ≤ 54 := by
  rw [sum_cross_eq_card_prod]
  have h := cayley_clique_bound (by omega) (by omega) f g (disj_range_of_ne hdisj) [9, 11, 13]
    (by intro c hc; simp at hc; rcases hc with rfl | rfl | rfl; exact hno9; exact hno11; exact hno13)
    [(0, 0), (0, 4), (0, 8), (5, 2), (5, 6)] (by decide)
  dsimp at h; omega

/-! ### Section 2: Induced-Subgraph Helpers & Exact Degree Decomposition -/



/-- Exact degree-sum decomposition across `O = range f` and `S = univ \ O`. -/
lemma deg_sum_decomp_OS {G : SimpleGraph (Fin 33)} {L : ℕ}
    (f : Copy (cycleGraph L) G) :
    let O : Finset (Fin 33) := Finset.univ.image (fun i : Fin L => f i)
    let S : Finset (Fin 33) := Finset.univ \ O
    ∑ v : Fin 33, (Finset.univ.filter (G.Adj v)).card =
      (∑ i : Fin L, (Finset.univ.filter (fun j : Fin L => G.Adj (f i) (f j))).card) +
      2 * (G.induce (S : Set (Fin 33))).edgeFinset.card +
      2 * ∑ v ∈ S, (Finset.univ.filter (fun i : Fin L => G.Adj v (f i))).card := by
  intro O S
  have hdisj : Disjoint O S := Finset.disjoint_sdiff
  have hunion : O ∪ S = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ O)
  have hf_inj : Function.Injective (fun i : Fin L => f i) := fun _ _ h => f.injective h
  have hsplit_v : ∀ v : Fin 33,
      (Finset.univ.filter (G.Adj v)).card =
      (Finset.univ.filter (fun i : Fin L => G.Adj v (f i))).card +
      (S.filter (G.Adj v)).card := by
    intro v
    have h1 : Finset.univ.filter (G.Adj v) = O.filter (G.Adj v) ∪ S.filter (G.Adj v) := by
      rw [← Finset.filter_union, hunion]
    have hd : Disjoint (O.filter (G.Adj v)) (S.filter (G.Adj v)) :=
      Finset.disjoint_filter_filter hdisj
    rw [h1, Finset.card_union_of_disjoint hd]
    congr 1
    symm
    apply Finset.card_bij (fun i _ => f i)
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hi).2⟩
    · intro i1 _ i2 _ hEq
      exact f.injective hEq
    · intro w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw).1
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩, rfl⟩
  have hsum_all : ∑ v : Fin 33, (Finset.univ.filter (G.Adj v)).card =
      ∑ v ∈ O, (Finset.univ.filter (G.Adj v)).card + ∑ v ∈ S, (Finset.univ.filter (G.Adj v)).card := by
    have : (∑ v : Fin 33, (Finset.univ.filter (G.Adj v)).card) =
        ∑ v ∈ O ∪ S, (Finset.univ.filter (G.Adj v)).card := by rw [hunion]
    rw [this, Finset.sum_union hdisj]
  rw [hsum_all]
  have hsumO : ∑ v ∈ O, (Finset.univ.filter (G.Adj v)).card =
      (∑ i : Fin L, (Finset.univ.filter (fun j : Fin L => G.Adj (f i) (f j))).card) +
      ∑ i : Fin L, (S.filter (G.Adj (f i))).card := by
    rw [Finset.sum_image (fun _ _ _ _ h => hf_inj h), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => hsplit_v (f i))
  have hsumS : ∑ v ∈ S, (Finset.univ.filter (G.Adj v)).card =
      (∑ v ∈ S, (Finset.univ.filter (fun i : Fin L => G.Adj v (f i))).card) +
      ∑ v ∈ S, (S.filter (G.Adj v)).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => hsplit_v v)
  have hcross_sym : ∑ i : Fin L, (S.filter (G.Adj (f i))).card =
      ∑ v ∈ S, (Finset.univ.filter (fun i : Fin L => G.Adj v (f i))).card := by
    have h1 : ∀ i : Fin L, (S.filter (G.Adj (f i))).card = ∑ v ∈ S, if G.Adj (f i) v then 1 else 0 :=
      fun i => by rw [Finset.card_filter]
    have h2 : ∀ v ∈ S, (Finset.univ.filter (fun i : Fin L => G.Adj v (f i))).card =
        ∑ i : Fin L, if G.Adj v (f i) then 1 else 0 :=
      fun v _ => by rw [Finset.card_filter]
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun i _ => ?_))
    by_cases h : G.Adj (f i) v
    · simp [h, h.symm]
    · have h' : ¬ G.Adj v (f i) := fun h2 => h h2.symm
      simp [h, h']
  have hS_edges : ∑ v ∈ S, (S.filter (G.Adj v)).card =
      2 * (G.induce (S : Set (Fin 33))).edgeFinset.card := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges (G.induce (S : Set (Fin 33)))]
    rw [← Finset.sum_attach S]
    refine Finset.sum_bij (fun x _ => (⟨x.1, x.2⟩ : ↑(S : Set (Fin 33))))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
      (fun y _ => ⟨⟨y.1, y.2⟩, Finset.mem_attach _ _, rfl⟩) (fun x _ => ?_)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    apply Finset.card_bij (fun w hw => (⟨w, (Finset.mem_filter.mp hw).1⟩ : ↑(S : Set (Fin 33))))
    · intro w hw; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hw).2
    · intro _ _ _ _ h; exact Subtype.mk.inj h
    · intro y hy
      exact ⟨y.1, Finset.mem_filter.mpr ⟨y.2, (SimpleGraph.mem_neighborFinset (G.induce (S : Set (Fin 33))) _ _).mp hy⟩, Subtype.ext rfl⟩
  rw [hsumO, hsumS, hcross_sym, hS_edges]; omega

/-- Saving cross-edges on a cycle `g : Copy (cycleGraph M) (G[S])`: if `cross(g, O) <= Bnd`
and every `v ∈ S` has `deg_O(v) <= 4`, then `cross(S, O) <= Bnd + 4 * (S.card - M)`. -/
lemma cross_saving_of_cycle {G : SimpleGraph (Fin 33)} {L M : ℕ}
    (f : Copy (cycleGraph L) G) {S : Finset (Fin 33)}
    (hdeg4 : ∀ v ∈ S, (Finset.univ.filter (fun i : Fin L => G.Adj v (f i))).card ≤ 4)
    (g : Copy (cycleGraph M) (G.induce (S : Set (Fin 33))))
    {Bnd : ℕ} (hBnd : ∑ a : Fin M, (Finset.univ.filter (fun i : Fin L => G.Adj (g a).1 (f i))).card ≤ Bnd) :
    ∑ v ∈ S, (Finset.univ.filter (fun i : Fin L => G.Adj v (f i))).card ≤ Bnd + 4 * (S.card - M) := by
  let C : Finset (Fin 33) := Finset.univ.image (fun a : Fin M => (g a).1)
  have hCsub : C ⊆ S := by
    intro v hv; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv; exact (g a).2
  have hginj : Function.Injective (fun a : Fin M => (g a).1) :=
    fun _ _ h => g.injective (Subtype.ext h)
  have hCcard : C.card = M := by
    rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
  have hdisj : Disjoint C (S \ C) := Finset.disjoint_sdiff
  have hunion : C ∪ (S \ C) = S := Finset.union_sdiff_of_subset hCsub
  have hscard : (S \ C).card = S.card - M := by
    rw [Finset.card_sdiff_of_subset hCsub, hCcard]
  have hsplit : ∑ v ∈ S, (Finset.univ.filter (fun i : Fin L => G.Adj v (f i))).card =
      (∑ v ∈ C, (Finset.univ.filter (fun i : Fin L => G.Adj v (f i))).card) +
      (∑ v ∈ S \ C, (Finset.univ.filter (fun i : Fin L => G.Adj v (f i))).card) := by
    conv_lhs => rw [← hunion]
    exact Finset.sum_union hdisj
  have h1 : ∑ v ∈ C, (Finset.univ.filter (fun i : Fin L => G.Adj v (f i))).card ≤ Bnd := by
    rw [Finset.sum_image (fun _ _ _ _ h => hginj h)]; exact hBnd
  have h2 : ∑ v ∈ S \ C, (Finset.univ.filter (fun i : Fin L => G.Adj v (f i))).card ≤ 4 * (S \ C).card := by
    calc ∑ v ∈ S \ C, (Finset.univ.filter (fun i : Fin L => G.Adj v (f i))).card
        ≤ ∑ _v ∈ S \ C, 4 := Finset.sum_le_sum (fun v hv => hdeg4 v (Finset.mem_sdiff.mp hv).1)
      _ = 4 * (S \ C).card := by simp [Nat.mul_comm]
  omega

/-- From a `C_12` in `G[S]` with diametral chord `(i0, i0 + 6)`, build TWO `C_7`s covering all 12
vertices of `C_12`, bounding `cross(C_12, C_13) <= 8 + 8 = 16`! -/
lemma cross_C12_chord_le_16 {G : SimpleGraph (Fin 33)}
    (f : Copy (cycleGraph 13) G)
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno11 : ¬ (cycleGraph 11 ⊑ G))
    {S : Finset (Fin 33)} (hS : ∀ v ∈ S, v ∉ Set.range f)
    (g : Copy (cycleGraph 12) (G.induce (S : Set (Fin 33))))
    (i0 : Fin 12) (hchord : G.Adj (g i0).1 (g ⟨(i0.val + 6) % 12, Nat.mod_lt _ (by omega)⟩).1) :
    ∑ a : Fin 12, (Finset.univ.filter (fun b : Fin 13 => G.Adj (g a).1 (f b))).card ≤ 16 := by
  let gG : Copy (cycleGraph 12) G := ⟨⟨fun i => (g i).1, fun h => g.toHom.map_rel' h⟩, fun _ _ h => g.injective (Subtype.ext h)⟩
  -- Helper: build a C_7 from starting index `k0 : Fin 12` along 6 cycle edges + chord `(k0, k0 + 6)`
  have hmakeC7 : ∀ (k0 : Fin 12),
      G.Adj (gG k0) (gG ⟨(k0.val + 6) % 12, Nat.mod_lt _ (by omega)⟩) →
      ∃ h : Copy (cycleGraph 7) G,
        (∀ t : Fin 7, h t = gG ⟨(k0.val + t.val) % 12, Nat.mod_lt _ (by omega)⟩) := by
    intro k0 hch
    let xs : Fin 7 → Fin 33 := fun t => gG ⟨(k0.val + t.val) % 12, Nat.mod_lt _ (by omega)⟩
    have hinj : Function.Injective xs := by
      intro a b hEq
      have hmod := congrArg Fin.val (gG.injective hEq)
      exact Fin.ext (mod_add_cancel k0.isLt (by omega) (by omega) hmod)
    have hadj : ∀ t : Fin 7, G.Adj (xs t) (xs ⟨(t.val + 1) % 7, Nat.mod_lt _ (by omega)⟩) := by
      intro t
      by_cases h6 : t.val = 6
      · have he1 : xs t = gG ⟨(k0.val + 6) % 12, Nat.mod_lt _ (by omega)⟩ := by
          dsimp [xs]; congr 1; exact Fin.ext (by simp [h6])
        have he2 : xs ⟨(t.val + 1) % 7, Nat.mod_lt _ (by omega)⟩ = gG k0 := by
          dsimp [xs]; congr 1; apply Fin.ext; dsimp
          rw [show (t.val + 1) % 7 = 0 by omega, Nat.add_zero, Nat.mod_eq_of_lt k0.isLt]
        rw [he1, he2]; exact hch.symm
      · have hmod : (t.val + 1) % 7 = t.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hst := copy_adj_step (by omega : 3 ≤ 12) gG ⟨(k0.val + t.val) % 12, Nat.mod_lt _ (by omega)⟩
        have heq : (⟨((k0.val + t.val) % 12 + 1) % 12, Nat.mod_lt _ (by omega)⟩ : Fin 12) =
            ⟨(k0.val + (t.val + 1) % 7) % 12, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp; rw [hmod, mod_add_step_eq]
        rw [heq] at hst; exact hst
    let c7 : Copy (cycleGraph 7) G :=
      ⟨⟨xs, by
        intro a b hab
        rw [SimpleGraph.cycleGraph_adj] at hab
        rcases hab with h | h
        · have hb : a = ⟨(b.val + 1) % 7, Nat.mod_lt _ (by omega)⟩ := by
            have hv := congrArg Fin.val h; simp only [Fin.val_sub, Fin.val_one' 7] at hv
            apply Fin.ext; dsimp; omega
          rw [hb]; exact (hadj b).symm
        · have ha : b = ⟨(a.val + 1) % 7, Nat.mod_lt _ (by omega)⟩ := by
            have hv := congrArg Fin.val h; simp only [Fin.val_sub, Fin.val_one' 7] at hv
            apply Fin.ext; dsimp; omega
          rw [ha]; exact hadj a⟩, hinj⟩
    exact ⟨c7, fun t => rfl⟩
  let i1 : Fin 12 := ⟨(i0.val + 6) % 12, Nat.mod_lt _ (by omega)⟩
  have hchord1 : G.Adj (gG i1) (gG ⟨(i1.val + 6) % 12, Nat.mod_lt _ (by omega)⟩) := by
    have heq : (⟨(i1.val + 6) % 12, Nat.mod_lt _ (by omega)⟩ : Fin 12) = i0 := by
      apply Fin.ext; dsimp [i1]; rw [Nat.mod_add_mod, show i0.val + 6 + 6 = i0.val + 12 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i0.isLt]
    rw [heq]; exact hchord.symm
  obtain ⟨c1, hc1⟩ := hmakeC7 i0 hchord
  obtain ⟨c2, hc2⟩ := hmakeC7 i1 hchord1
  have hdisj1 : ∀ a b, c1 a ≠ f b := by
    intro a b hEq; rw [hc1 a] at hEq
    exact hS (g _).1 (g _).2 ⟨b, hEq.symm⟩
  have hdisj2 : ∀ a b, c2 a ≠ f b := by
    intro a b hEq; rw [hc2 a] at hEq
    exact hS (g _).1 (g _).2 ⟨b, hEq.symm⟩
  have hb1 : ∑ t : Fin 7, (Finset.univ.filter (fun b : Fin 13 => G.Adj (c1 t) (f b))).card ≤ 8 := by
    rw [sum_cross_eq_card_prod]; exact cross_C7_C13 c1 f (disj_range_of_ne hdisj1) hno9 hno11
  have hb2 : ∑ t : Fin 7, (Finset.univ.filter (fun b : Fin 13 => G.Adj (c2 t) (f b))).card ≤ 8 := by
    rw [sum_cross_eq_card_prod]; exact cross_C7_C13 c2 f (disj_range_of_ne hdisj2) hno9 hno11
  -- Partition Fin 12 into {i0 + t | t < 6} ∪ {i0 + 6 + t | t < 6}, each a sub-sum of c1 / c2!
  let degO : Fin 12 → ℕ := fun a => (Finset.univ.filter (fun b : Fin 13 => G.Adj (g a).1 (f b))).card
  have hsum12 : ∑ a : Fin 12, degO a =
      (∑ t : Fin 6, degO ⟨(i0.val + t.val) % 12, Nat.mod_lt _ (by omega)⟩) +
      (∑ t : Fin 6, degO ⟨(i1.val + t.val) % 12, Nat.mod_lt _ (by omega)⟩) := by
    let shift : Fin 12 → Fin 12 := fun k => ⟨(i0.val + k.val) % 12, Nat.mod_lt _ (by omega)⟩
    have hbij : ∑ a : Fin 12, degO a = ∑ k : Fin 12, degO (shift k) := by
      symm; refine Finset.sum_bij (fun k _ => shift k) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (mod_add_cancel i0.isLt a.isLt b.isLt (congrArg Fin.val h)))
        (fun y _ => ⟨⟨(y.val + 12 - i0.val) % 12, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, by
          apply Fin.ext; dsimp [shift]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i0.val + (y.val + 12 - i0.val) = y.val + 12 by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]⟩)
        (fun _ _ => rfl)
    rw [hbij]
    have hsplit : ∑ k : Fin 12, degO (shift k) =
        (∑ k ∈ Finset.univ.filter (fun k : Fin 12 => k.val < 6), degO (shift k)) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin 12 => ¬ (k.val < 6)), degO (shift k)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    apply congrArg₂ (· + ·)
    · refine Finset.sum_bij (fun k hk => (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin 6))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun t _ => ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    · refine Finset.sum_bij (fun k hk => (⟨k.val - 6, by have := (Finset.mem_filter.mp hk).2; omega⟩ : Fin 6))
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => by
          have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
          have hv := Fin.mk.inj h; exact Fin.ext (by omega))
        (fun t _ => ⟨⟨t.val + 6, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun k hk => by
          have hk' := (Finset.mem_filter.mp hk).2
          congr 1; apply Fin.ext; dsimp [shift, i1]
          rw [Nat.mod_add_mod]; congr 1; omega)
  have hle1 : ∑ t : Fin 6, degO ⟨(i0.val + t.val) % 12, Nat.mod_lt _ (by omega)⟩ ≤ 8 := by
    have hsub : ∑ t : Fin 6, degO ⟨(i0.val + t.val) % 12, Nat.mod_lt _ (by omega)⟩ ≤
        ∑ t : Fin 7, (Finset.univ.filter (fun b : Fin 13 => G.Adj (c1 t) (f b))).card := by
      have hcast : ∑ t : Fin 6, degO ⟨(i0.val + t.val) % 12, Nat.mod_lt _ (by omega)⟩ =
          ∑ t : Fin 6, (Finset.univ.filter (fun b : Fin 13 => G.Adj (c1 t.castSucc) (f b))).card :=
        Finset.sum_congr rfl (fun t _ => by dsimp [degO]; rw [hc1 t.castSucc]; rfl)
      rw [hcast, Fin.sum_univ_castSucc (n := 6)]; omega
    exact le_trans hsub hb1
  have hle2 : ∑ t : Fin 6, degO ⟨(i1.val + t.val) % 12, Nat.mod_lt _ (by omega)⟩ ≤ 8 := by
    have hsub : ∑ t : Fin 6, degO ⟨(i1.val + t.val) % 12, Nat.mod_lt _ (by omega)⟩ ≤
        ∑ t : Fin 7, (Finset.univ.filter (fun b : Fin 13 => G.Adj (c2 t) (f b))).card := by
      have hcast : ∑ t : Fin 6, degO ⟨(i1.val + t.val) % 12, Nat.mod_lt _ (by omega)⟩ =
          ∑ t : Fin 6, (Finset.univ.filter (fun b : Fin 13 => G.Adj (c2 t.castSucc) (f b))).card :=
        Finset.sum_congr rfl (fun t _ => by dsimp [degO]; rw [hc2 t.castSucc]; rfl)
      rw [hcast, Fin.sum_univ_castSucc (n := 6)]; omega
    exact le_trans hsub hb2
  change ∑ a : Fin 12, degO a ≤ 16
  omega




lemma arith_Lge17_c :
    ∀ L : Fin 34, 17 ≤ L.val →
      (fun (L : ℕ) => if L = 11 then 19 else if L = 13 then 27 else if L = 15 then 24 else if L = 17 then 27 else L + 6) L.val + max 43 ((33 - L.val) * (33 - L.val) / 4) + 4 * (33 - L.val) ≤ 175 := by decide

lemma arith_bip13_c :
    ∀ m : Fin 21, 14 ≤ m.val →
      27 + (match m.val with | 14 => 90 | 15 => 98 | 16 => 107 | 17 => 116 | 18 => 125 | 19 => 134 | 20 => 144 | _ => 200) +
        (21 - m.val) * (20 - m.val) / 2 + 4 * (20 - m.val) ≤ 175 := by decide

end N9Case1Lge13


namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1

open SimpleGraph
open Classical

/-- `H1`: Bipartite `AsymDFLY` edge+cross bound against `C_13` (`14 <= |B| <= 20`). -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 33),
    ¬ (cycleGraph 9 ⊑ G) →
    ¬ (cycleGraph 11 ⊑ G) →
    (∀ S : Finset (Fin 33), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ 13) →
    ∀ f : Copy (cycleGraph 13) G,
    ∀ B : Finset (Fin 33),
      (∀ v ∈ B, v ∉ Set.range f) →
      14 ≤ B.card → B.card ≤ 20 →
      (G.induce (B : Set (Fin 33))).IsBipartite →
      (G.induce (B : Set (Fin 33))).edgeFinset.card +
        ∑ v ∈ B, (Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))).card ≤ (match B.card with | 14 => 90 | 15 => 98 | 16 => 107 | 17 => 116 | 18 => 125 | 19 => 134 | 20 => 144 | _ => 200)

/-- `H2`: Block-cut DP edge bounds (`Kopylov + Bollobas`) for induced subgraphs of order `<= 20`. -/
def H2 : Prop :=
  (∀ (G : SimpleGraph (Fin 33)) (S : Finset (Fin 33)),
    S.card = 20 →
    (∀ c, 6 ≤ c → ¬ (cycleGraph c ⊑ G.induce (S : Set (Fin 33)))) →
    (G.induce (S : Set (Fin 33))).edgeFinset.card ≤ 46) ∧
  (∀ (G : SimpleGraph (Fin 33)) (S : Finset (Fin 33)),
    S.card = 18 →
    ¬ (cycleGraph 9 ⊑ G.induce (S : Set (Fin 33))) →
    (∀ c, 10 ≤ c → ¬ (cycleGraph c ⊑ G.induce (S : Set (Fin 33)))) →
    (G.induce (S : Set (Fin 33))).edgeFinset.card ≤ 63) ∧
  (∀ (G : SimpleGraph (Fin 33)) (S : Finset (Fin 33)),
    S.card ≤ 20 →
    ¬ (cycleGraph 9 ⊑ G.induce (S : Set (Fin 33))) →
    (G.induce (S : Set (Fin 33))).edgeFinset.card ≤ max 43 (S.card * S.card / 4)) ∧
  (∀ (G : SimpleGraph (Fin 33)) (S : Finset (Fin 33)),
    S.card = 20 →
    ¬ (cycleGraph 9 ⊑ G.induce (S : Set (Fin 33))) →
    (∃ B ⊆ S, 14 ≤ B.card ∧ (G.induce (B : Set (Fin 33))).IsBipartite ∧
      (G.induce (S : Set (Fin 33))).edgeFinset.card ≤
        (G.induce (B : Set (Fin 33))).edgeFinset.card + (21 - B.card) * (20 - B.card) / 2) ∨
    (∃ B ⊆ S, (3 ≤ B.card ∧ ∀ v : (B : Set (Fin 33)), ((G.induce (B : Set (Fin 33))).induce {u | u ≠ v}).Connected) ∧ ¬ (G.induce (B : Set (Fin 33))).IsBipartite ∧
      ∃ c, 11 ≤ c ∧ cycleGraph c ⊑ G.induce (B : Set (Fin 33))) ∨
    ((∃ B ⊆ S, (3 ≤ B.card ∧ ∀ v : (B : Set (Fin 33)), ((G.induce (B : Set (Fin 33))).induce {u | u ≠ v}).Connected) ∧ ¬ (G.induce (B : Set (Fin 33))).IsBipartite ∧
        cycleGraph 10 ⊑ G.induce (B : Set (Fin 33))) ∧
      (G.induce (S : Set (Fin 33))).edgeFinset.card ≤ 85) ∨
    ((G.induce (S : Set (Fin 33))).edgeFinset.card ≤ 71 ∧
      ∀ c, 13 ≤ c → ¬ (cycleGraph c ⊑ G.induce (S : Set (Fin 33)))))

/-- `H3`: Odd-Ear Parity Miracle for 2-connected non-bipartite `C_{>=9}`-odd-free induced blocks. -/
def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 33)) (B : Finset (Fin 33)),
    (3 ≤ B.card ∧ ∀ v : (B : Set (Fin 33)), ((G.induce (B : Set (Fin 33))).induce {u | u ≠ v}).Connected) →
    ¬ (G.induce (B : Set (Fin 33))).IsBipartite →
    (∀ L : ℕ, 9 ≤ L → Odd L → ¬ (cycleGraph L ⊑ G.induce (B : Set (Fin 33)))) →
    (∀ r : ℕ, 7 ≤ r → ¬ (cycleGraph (2 * r) ⊑ G.induce (B : Set (Fin 33)))) ∧
    (cycleGraph 10 ⊑ G.induce (B : Set (Fin 33)) → cycleGraph 7 ⊑ G.induce (B : Set (Fin 33))) ∧
    (∀ f : Copy (cycleGraph 12) (G.induce (B : Set (Fin 33))),
      ∃ i : Fin 12, (G.induce (B : Set (Fin 33))).Adj (f i) (f ⟨(i.val + 6) % 12, by omega⟩))


theorem main : H1 → H2 → H3 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 G hAlpha L hL13 hLodd hMin f hNo2
  have hLle33 : L ≤ 33 := by
    have := Fintype.card_le_of_injective f f.injective
    rw [Fintype.card_fin, Fintype.card_fin] at this; exact this
  have hno9 : ¬ (cycleGraph 9 ⊑ G) := hMin 9 (by omega) (by omega) ⟨4, by omega⟩
  have hno11 : ¬ (cycleGraph 11 ⊑ G) := hMin 11 (by omega) (by omega) ⟨5, by omega⟩
  let O : Finset (Fin 33) := Finset.univ.image (fun i : Fin L => f i)
  let S : Finset (Fin 33) := Finset.univ \ O
  have hf_inj : Function.Injective (fun i : Fin L => f i) := fun _ _ h => f.injective h
  have hOcard : O.card = L := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hScard : S.card = 33 - L := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hOcard]
  have hSnotO : ∀ v ∈ S, v ∉ Set.range f := by
    intro v hv ⟨i, hi⟩
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
  let liftF : ∀ {T : Finset (Fin 33)} {c : ℕ}, Copy (cycleGraph c) (G.induce (T : Set (Fin 33))) → Copy (cycleGraph c) G :=
    fun g => ⟨⟨fun i => (g i).1, fun h => g.toHom.map_rel' h⟩, fun _ _ h => g.injective (Subtype.ext h)⟩
  let monoF : ∀ {B T : Finset (Fin 33)} {c : ℕ}, B ⊆ T → Copy (cycleGraph c) (G.induce (B : Set (Fin 33))) → Copy (cycleGraph c) (G.induce (T : Set (Fin 33))) :=
    fun hBT g => ⟨⟨fun i => ⟨(g i).1, hBT (g i).2⟩, fun h => g.toHom.map_rel' h⟩, fun _ _ h => g.injective (Subtype.ext (Subtype.mk.inj h))⟩
  let toCompl : ∀ {c : ℕ}, Copy (cycleGraph c) (G.induce (S : Set (Fin 33))) → Copy (cycleGraph c) (G.induce (Set.range f)ᶜ) :=
    fun g => ⟨⟨fun i => ⟨(g i).1, hSnotO (g i).1 (g i).2⟩, fun h => g.toHom.map_rel' h⟩, fun _ _ h => g.injective (Subtype.ext (Subtype.mk.inj h))⟩
  have hno9S : ¬ (cycleGraph 9 ⊑ G.induce (S : Set (Fin 33))) :=
    fun ⟨g⟩ => hno9 ⟨liftF g⟩
  have hnoOddS : ∀ c : ℕ, 9 ≤ c → Odd c → ¬ (cycleGraph c ⊑ G.induce (S : Set (Fin 33))) := by
    intro c hc9 hcodd ⟨g⟩
    by_cases hc11 : 11 ≤ c
    · exact hNo2 c hc11 hcodd ⟨toCompl g⟩
    · have : c = 9 := by rcases hcodd with ⟨m, hm⟩; omega
      subst this; exact hno9S ⟨g⟩
  have hdeg4 : ∀ v ∈ S, (Finset.univ.filter (fun i : Fin L => G.Adj v (f i))).card ≤ 4 :=
    fun v hv => N9Cyclic.ext_deg_min_ge13 hL13 hLodd f hMin (hSnotO v hv)
  have hintra := N9Cyclic.intra_O_min_ge13 hL13 hLodd f hMin
  have hdecomp := N9Case1Lge13.deg_sum_decomp_OS f
  change ∑ v : Fin 33, (Finset.univ.filter (G.Adj v)).card =
      (∑ i : Fin L, (Finset.univ.filter (fun j : Fin L => G.Adj (f i) (f j))).card) +
      2 * (G.induce (S : Set (Fin 33))).edgeFinset.card +
      2 * ∑ v ∈ S, (Finset.univ.filter (fun i : Fin L => G.Adj v (f i))).card at hdecomp
  have hcross4 : ∑ v ∈ S, (Finset.univ.filter (fun i : Fin L => G.Adj v (f i))).card ≤ 4 * S.card := by
    calc ∑ v ∈ S, (Finset.univ.filter (fun i : Fin L => G.Adj v (f i))).card
        ≤ ∑ _v ∈ S, 4 := Finset.sum_le_sum hdeg4
      _ = 4 * S.card := by simp [Nat.mul_comm]
  by_cases hL17 : 17 ≤ L
  · have heS := h2.2.2.1 G S (by omega) hno9S
    have harith := N9Case1Lge13.arith_Lge17_c ⟨L, by omega⟩ hL17
    dsimp at harith hintra
    rw [hScard] at heS hcross4
    omega
  · by_cases hL15 : L = 15
    · subst hL15
      have hno13 : ¬ (cycleGraph 13 ⊑ G) := hMin 13 (by omega) (by omega) ⟨6, by omega⟩
      have hS18 : S.card = 18 := by omega
      dsimp at hintra
      by_cases hEx10 : ∃ c : ℕ, 10 ≤ c ∧ cycleGraph c ⊑ G.induce (S : Set (Fin 33))
      · obtain ⟨c, hc10, ⟨gc⟩⟩ := hEx10
        have hcle18 : c ≤ 18 := by
          have := Fintype.card_le_of_injective gc gc.injective
          have hcS : Fintype.card (S : Set (Fin 33)) = S.card := Fintype.card_coe S
          rw [Fintype.card_fin, hcS, hS18] at this; exact this
        have hceven : Even c := by
          rcases Nat.even_or_odd c with he | ho
          · exact he
          · exact False.elim (hnoOddS c (by omega) ho ⟨gc⟩)
        have hcross_le62 : ∑ v ∈ S, (Finset.univ.filter (fun i : Fin 15 => G.Adj v (f i))).card ≤ 62 := by
          have hdisj : ∀ a b, (liftF gc) a ≠ f b :=
            fun a b h => hSnotO (gc a).1 (gc a).2 ⟨b, h.symm⟩
          have hc_cases : c = 10 ∨ c = 12 ∨ c = 14 ∨ c = 16 ∨ c = 18 := by
            rcases hceven with ⟨m, hm⟩; omega
          rcases hc_cases with rfl | rfl | rfl | rfl | rfl
          · have hb := N9Case1Lge13.cross_C10_C15 (liftF gc) f hdisj hno9 hno11 hno13
            have hs := N9Case1Lge13.cross_saving_of_cycle f hdeg4 gc hb; rw [hS18] at hs; omega
          · have hb := N9Case1Lge13.cross_C12_C15 (liftF gc) f hdisj hno9 hno11 hno13
            have hs := N9Case1Lge13.cross_saving_of_cycle f hdeg4 gc hb; rw [hS18] at hs; omega
          · have hb := N9Case1Lge13.cross_C14_C15 (liftF gc) f hdisj hno9 hno11 hno13
            have hs := N9Case1Lge13.cross_saving_of_cycle f hdeg4 gc hb; rw [hS18] at hs; omega
          · have hb := N9Case1Lge13.cross_C16_C15 (liftF gc) f hdisj hno9 hno11 hno13
            have hs := N9Case1Lge13.cross_saving_of_cycle f hdeg4 gc hb; rw [hS18] at hs; omega
          · have hb := N9Case1Lge13.cross_C18_C15 (liftF gc) f hdisj hno9 hno11 hno13
            have hs := N9Case1Lge13.cross_saving_of_cycle f hdeg4 gc hb; rw [hS18] at hs; omega
        have heS := h2.2.2.1 G S (by omega) hno9S
        rw [hS18] at heS
        omega
      · push Not at hEx10
        have heS := h2.2.1 G S hS18 hno9S (fun c hc hsub => (hEx10 c hc).false hsub.some)
        rw [hS18] at hcross4
        omega
    · have hL13eq : L = 13 := by rcases hLodd with ⟨m, hm⟩; omega
      subst hL13eq
      have hS20 : S.card = 20 := by omega
      dsimp at hintra
      rcases h2.2.2.2 G S hS20 hno9S with
        ⟨B, hBS, hB14, hBbip, hSeB⟩ |
        ⟨B, hBS, hB2c, hBnb, c, hc11, ⟨gc⟩⟩ |
        ⟨⟨B, hBS, hB2c, hBnb, hC10B⟩, hSeK11⟩ |
        ⟨hSeKop9, hno13S⟩
      · have hBle20 : B.card ≤ 20 := by have := Finset.card_le_card hBS; omega
        have hBnotO : ∀ v ∈ B, v ∉ Set.range f := fun v hv => hSnotO v (hBS hv)
        have hBbound := h1 G hno9 hno11 hAlpha f B hBnotO hB14 hBle20 hBbip
        have hcross_split :
            ∑ v ∈ S, (Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))).card ≤
            (∑ v ∈ B, (Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))).card) +
            4 * (20 - B.card) := by
          have hdisj : Disjoint B (S \ B) := Finset.disjoint_sdiff
          have hunion : B ∪ (S \ B) = S := Finset.union_sdiff_of_subset hBS
          have hsc : (S \ B).card = 20 - B.card := by rw [Finset.card_sdiff_of_subset hBS, hS20]
          have hsp : ∑ v ∈ S, (Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))).card =
              (∑ v ∈ B, (Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))).card) +
              (∑ v ∈ S \ B, (Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))).card) := by
            conv_lhs => rw [← hunion]; exact Finset.sum_union hdisj
          have h2s : ∑ v ∈ S \ B, (Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))).card ≤
              4 * (S \ B).card := by
            calc ∑ v ∈ S \ B, (Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))).card
                ≤ ∑ _v ∈ S \ B, 4 := Finset.sum_le_sum (fun v hv => hdeg4 v (Finset.mem_sdiff.mp hv).1)
              _ = 4 * (S \ B).card := by simp [Nat.mul_comm]
          omega
        have harith := N9Case1Lge13.arith_bip13_c ⟨B.card, by omega⟩ hB14
        dsimp at harith
        omega
      · have hnoOddB : ∀ L0 : ℕ, 9 ≤ L0 → Odd L0 → ¬ (cycleGraph L0 ⊑ G.induce (B : Set (Fin 33))) :=
          fun L0 h9 hodd ⟨g⟩ => hnoOddS L0 h9 hodd ⟨monoF hBS g⟩
        have hmir := h3 G B hB2c hBnb hnoOddB
        have hceven : Even c := by
          rcases Nat.even_or_odd c with he | ho
          · exact he
          · exact False.elim (hnoOddB c (by omega) ho ⟨gc⟩)
        obtain ⟨r, hr⟩ := hceven
        have hr_eq6 : r = 6 := by
          by_contra hne
          have hr7 : 7 ≤ r := by omega
          have hc2r : c = 2 * r := by omega
          subst hc2r
          exact hmir.1 r hr7 ⟨gc⟩
        have hc12 : c = 12 := by omega
        subst hc12
        obtain ⟨i0, hchord⟩ := hmir.2.2 gc
        have hc12_cross := N9Case1Lge13.cross_C12_chord_le_16 f hno9 hno11 hSnotO (monoF hBS gc) i0 hchord
        have hcross48 := N9Case1Lge13.cross_saving_of_cycle f hdeg4 (monoF hBS gc) hc12_cross
        have heS := h2.2.2.1 G S (by omega) hno9S
        rw [hS20] at heS hcross48
        omega
      · have hnoOddB : ∀ L0 : ℕ, 9 ≤ L0 → Odd L0 → ¬ (cycleGraph L0 ⊑ G.induce (B : Set (Fin 33))) :=
          fun L0 h9 hodd ⟨g⟩ => hnoOddS L0 h9 hodd ⟨monoF hBS g⟩
        obtain ⟨g7⟩ := (h3 G B hB2c hBnb hnoOddB).2.1 hC10B
        have g7S := monoF hBS g7
        have hdisj : Disjoint (Set.range (liftF g7S)) (Set.range f) :=
          N9Case1Lge13.disj_range_of_ne (fun a b h => hSnotO (g7S a).1 (g7S a).2 ⟨b, h.symm⟩)
        have hb7 : ∑ a : Fin 7, (Finset.univ.filter (fun b : Fin 13 => G.Adj (g7S a).1 (f b))).card ≤ 8 := by
          rw [N9Case1Lge13.sum_cross_eq_card_prod (fun a => (g7S a).1) (fun b => f b)]
          exact N9Cyclic.cross_C7_C13 (liftF g7S) f hdisj hno9 hno11
        have hcross60 := N9Case1Lge13.cross_saving_of_cycle f hdeg4 g7S hb7
        rw [hS20] at hcross60
        omega
      · by_cases hC7 : cycleGraph 7 ⊑ G.induce (S : Set (Fin 33))
        · obtain ⟨g⟩ := hC7
          have hb : ∑ a : Fin 7, (Finset.univ.filter (fun b : Fin 13 => G.Adj (g a).1 (f b))).card ≤ 8 := by
            rw [N9Case1Lge13.sum_cross_eq_card_prod (fun a => (g a).1) (fun b => f b)]
            exact N9Cyclic.cross_C7_C13 (liftF g) f (N9Case1Lge13.disj_range_of_ne (fun a b h => hSnotO (g a).1 (g a).2 ⟨b, h.symm⟩)) hno9 hno11
          have hs := N9Case1Lge13.cross_saving_of_cycle f hdeg4 g hb; rw [hS20] at hs; omega
        · by_cases hC8 : cycleGraph 8 ⊑ G.induce (S : Set (Fin 33))
          · obtain ⟨g⟩ := hC8
            have hb : ∑ a : Fin 8, (Finset.univ.filter (fun b : Fin 13 => G.Adj (g a).1 (f b))).card ≤ 26 := by
              rw [N9Case1Lge13.sum_cross_eq_card_prod (fun a => (g a).1) (fun b => f b)]
              exact N9Cyclic.cross_C8_C13 (liftF g) f (N9Case1Lge13.disj_range_of_ne (fun a b h => hSnotO (g a).1 (g a).2 ⟨b, h.symm⟩)) hno9 hno11
            have hs := N9Case1Lge13.cross_saving_of_cycle f hdeg4 g hb; rw [hS20] at hs; omega
          · by_cases hC6 : cycleGraph 6 ⊑ G.induce (S : Set (Fin 33))
            · obtain ⟨g⟩ := hC6
              have hb : ∑ a : Fin 6, (Finset.univ.filter (fun b : Fin 13 => G.Adj (g a).1 (f b))).card ≤ 15 := by
                rw [N9Case1Lge13.sum_cross_eq_card_prod (fun a => (g a).1) (fun b => f b)]
                exact N9Cyclic.cross_C6_C13 (liftF g) f (N9Case1Lge13.disj_range_of_ne (fun a b h => hSnotO (g a).1 (g a).2 ⟨b, h.symm⟩)) hno9 hno11
              have hs := N9Case1Lge13.cross_saving_of_cycle f hdeg4 g hb; rw [hS20] at hs; omega
            · by_cases hC10 : cycleGraph 10 ⊑ G.induce (S : Set (Fin 33))
              · obtain ⟨g⟩ := hC10
                have hb := N9Case1Lge13.cross_C10_C13 (liftF g) f (fun a b h => hSnotO (g a).1 (g a).2 ⟨b, h.symm⟩) hno9 hno11
                have hs := N9Case1Lge13.cross_saving_of_cycle f hdeg4 g hb; rw [hS20] at hs; omega
              · by_cases hC12 : cycleGraph 12 ⊑ G.induce (S : Set (Fin 33))
                · obtain ⟨g⟩ := hC12
                  have hb := N9Case1Lge13.cross_C12_C13 (liftF g) f (fun a b h => hSnotO (g a).1 (g a).2 ⟨b, h.symm⟩) hno9 hno11
                  have hs := N9Case1Lge13.cross_saving_of_cycle f hdeg4 g hb; rw [hS20] at hs; omega
                · have hno6 : ∀ c, 6 ≤ c → ¬ (cycleGraph c ⊑ G.induce (S : Set (Fin 33))) := by
                    intro c hc6
                    by_cases hc13 : 13 ≤ c
                    · exact hno13S c hc13
                    · have hcases : c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 := by omega
                      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact hC6
                      · exact hC7
                      · exact hC8
                      · exact hno9S
                      · exact hC10
                      · exact hnoOddS 11 (by omega) ⟨5, by omega⟩
                      · exact hC12
                  have heS5 := h2.1 G S hS20 hno6
                  rw [hS20] at hcross4
                  omega


end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
