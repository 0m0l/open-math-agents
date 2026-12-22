import OMAReductions.R_oeis_a006946_R2_H2_R1_H2_R2

-- Step oeis-a006946.R2.H2.R1.H2.R2.H1: indepNum 19 + 1 ≤ 2 * indepNum 18.
-- Upper bound at order 19: Lichiardopol's odd-order bound, reusing the general counting theorem
-- of proofs/oeis-a006946.R2.H2.R1.H1.lean (namespace A006946H1, copied verbatim below).
-- Lower bound at order 18: an explicit independent set of size 124174, found as a maximum
-- directed cut of the order-17 de Bruijn graph (vertex u of order 18 = arc u[0..16] -> u[1..17];
-- chosen iff its tail is labelled source and its head sink) and checked by kernel evaluation.

-- Copied from proofs/oeis-a006946.R2.H2.R1.H1.lean (upstream main).
namespace A006946H1

open OMA.S_oeis_a006946

variable {n : ℕ} [NeZero n]

/-- Cyclic left rotation of a binary word. -/
def rot (u : Fin n → Bool) : Fin n → Bool := fun i => u (i + 1)

lemma rot_iter (j : ℕ) (u : Fin n → Bool) (i : Fin n) :
    rot^[j] u i = u ⟨(i.val + j) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
  induction j generalizing u with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.add_zero]
    congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [rot]
    congr 1
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', ← Nat.add_mod, Nat.add_assoc]

lemma rot_iter_n (u : Fin n → Bool) : rot^[n] u = u := by
  funext i; rw [rot_iter]; congr 1; apply Fin.ext
  simp [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

lemma rot_injective : Function.Injective (rot : (Fin n → Bool) → (Fin n → Bool)) := by
  intro u v h
  funext i
  have := congrFun h (i - 1)
  simpa [rot] using this

lemma rot_bijective : Function.Bijective (rot : (Fin n → Bool) → (Fin n → Bool)) :=
  ⟨rot_injective, fun v => ⟨fun i => v (i - 1), by funext i; simp [rot]⟩⟩

lemma shifts_rot (u : Fin n → Bool) : shiftsTo u (rot u) := by
  intro i h
  simp only [rot]
  congr 1
  apply Fin.ext
  rw [Fin.val_add]
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  rw [h1, Nat.mod_eq_of_lt h]

lemma rot_iter_comm (j : ℕ) (u : Fin n → Bool) : rot (rot^[j] u) = rot^[j] (rot u) :=
  (Function.iterate_succ_apply' rot j u).symm.trans (Function.iterate_succ_apply rot j u)

/-- In an independent set, a word and its rotation are both present only for constants. -/
lemma no_two {S : Finset (Fin n → Bool)} (hS : isIndependent S) {u : Fin n → Bool}
    (hu : u ∈ S) (hr : rot u ∈ S) : rot u = u := by
  by_contra h
  exact hS u hu (rot u) hr ⟨fun e => h e.symm, Or.inl (shifts_rot u)⟩

/-- Gaps: a word and its rotation both outside S. -/
def G (S : Finset (Fin n → Bool)) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun u => u ∉ S ∧ rot u ∉ S)

lemma card_preimage_bij {φ : (Fin n → Bool) → (Fin n → Bool)} (hφ : Function.Bijective φ)
    (A : Finset (Fin n → Bool)) : (Finset.univ.filter (fun u => φ u ∈ A)).card = A.card := by
  classical
  let e := Equiv.ofBijective φ hφ
  have : Finset.univ.filter (fun u => φ u ∈ A) = A.map e.symm.toEmbedding := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_symm]
    rfl
  rw [this, Finset.card_map]

/-- The gap identity: 2 |S| + |G| ≤ 2^n + (constants in S). -/
lemma gap_identity {S : Finset (Fin n → Bool)} (hS : isIndependent S) :
    2 * S.card + (G S).card ≤ 2 ^ n + (S.filter (fun u => rot u = u)).card := by
  classical
  set T := Finset.univ.filter (fun u => rot u ∈ S)
  have hT : T.card = S.card := card_preimage_bij rot_bijective S
  have hGc : G S = Finset.univ \ (S ∪ T) := by
    ext u; simp [G, T]
  have hU : (S ∪ T).card + (G S).card = 2 ^ n := by
    rw [hGc, add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)]
    simp
  have hI : S ∩ T ⊆ S.filter (fun u => rot u = u) := by
    intro u hu
    simp only [Finset.mem_inter, T, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact Finset.mem_filter.mpr ⟨hu.1, no_two hS hu.1 hu.2⟩
  have h1 := Finset.card_union_add_card_inter S T
  have h2 := Finset.card_le_card hI
  omega

/-- Gap count along the orbit window of u. -/
def f (S : Finset (Fin n → Bool)) (u : Fin n → Bool) : ℕ :=
  ((Finset.range n).filter (fun j => rot^[j] u ∈ G S)).card

lemma sum_f (S : Finset (Fin n → Bool)) :
    ∑ u, f S u = n * (G S).card := by
  classical
  unfold f
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ j ∈ Finset.range n,
      (∑ u : Fin n → Bool, if rot^[j] u ∈ G S then 1 else 0) = (G S).card := by
    intro j _
    rw [← Finset.card_filter]
    exact card_preimage_bij (rot_bijective.iterate j) (G S)
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]

lemma iter_ne {u : Fin n → Bool} (hnc : rot u ≠ u) (j : ℕ) :
    rot (rot^[j] u) ≠ rot^[j] u := by
  rw [rot_iter_comm]
  exact fun h => hnc ((rot_bijective.iterate j).1 h)

/-- Alternation: with no gap in a stretch, membership flips at each step. -/
lemma alt {S : Finset (Fin n → Bool)} (hS : isIndependent S) {u : Fin n → Bool}
    (hnc : rot u ≠ u) (s t : ℕ) (hno : ∀ j, s ≤ j → j < s + t → rot^[j] u ∉ G S) :
    (rot^[s + t] u ∈ S ↔ (rot^[s] u ∈ S ↔ Even t)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ih' := ih (fun j h1 h2 => hno j h1 (by omega))
    have hg := hno (s + t) (by omega) (by omega)
    set x := rot^[s + t] u
    have hx : rot^[s + (t + 1)] u = rot x := by
      rw [← add_assoc, Function.iterate_succ_apply']
    have hne := iter_ne hnc (s + t)
    have notboth : ¬ (x ∈ S ∧ rot x ∈ S) := fun h => hne (no_two hS h.1 h.2)
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    rw [hx, Nat.even_add_one]
    constructor
    · intro h
      have : x ∉ S := fun hx' => notboth ⟨hx', h⟩
      tauto
    · intro h
      by_contra h'
      exact hg ⟨by tauto, h'⟩

/-- Every window of odd length p holds a gap when rot^p fixes u. -/
lemma window {S : Finset (Fin n → Bool)} (hS : isIndependent S) {u : Fin n → Bool}
    (hnc : rot u ≠ u) {p : ℕ} (hp : rot^[p] u = u) (hodd : ¬ Even p) (s : ℕ) :
    ∃ j, s ≤ j ∧ j < s + p ∧ rot^[j] u ∈ G S := by
  by_contra hc
  push Not at hc
  have h := alt hS hnc s p (fun j h1 h2 => hc j h1 h2)
  rw [Function.iterate_add_apply, hp] at h
  tauto

/-- If rot^p fixes u (p odd, n = p q), the window [0, n) holds at least q gaps. -/
lemma f_ge {S : Finset (Fin n → Bool)} (hS : isIndependent S) {u : Fin n → Bool}
    (hnc : rot u ≠ u) {p q : ℕ} (hp : rot^[p] u = u) (hodd : ¬ Even p) (hn : n = p * q) :
    q ≤ f S u := by
  classical
  have hw := fun t => window hS hnc hp hodd (p * t)
  choose g hg1 hg2 hg3 using hw
  unfold f
  have : (Finset.range q).card ≤ ((Finset.range n).filter (fun j => rot^[j] u ∈ G S)).card := by
    apply Finset.card_le_card_of_injOn g
    · intro t ht
      simp only [Finset.coe_range, Set.mem_Iio] at ht
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
      refine ⟨?_, hg3 t⟩
      have := hg2 t
      have : p * t + p ≤ p * q := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left p ht
      omega
    · intro a _ b _ hab
      have ha1 := hg1 a; have ha2 := hg2 a; have hb1 := hg1 b; have hb2 := hg2 b
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have : p * a + p ≤ p * b := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left p h
        omega
      · have : p * b + p ≤ p * a := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left p h
        omega
  simpa using this

/-! Part 2: the explicit words of Lichiardopol's chain (n = 2m+1, 1 ≤ s ≤ m, a = n - 2s):
V s = 0^a (01)^s, B s = 0^a (10)^s, A s = (01)^s 0^a, U s = (10)^s 0^a. -/

def Vw (s : ℕ) : Fin n → Bool := fun i => decide (n - 2 * s ≤ i.val ∧ i.val % 2 = 0)
def Bw (s : ℕ) : Fin n → Bool := fun i => decide (n - 2 * s ≤ i.val ∧ i.val % 2 = 1)
def Aw (s : ℕ) : Fin n → Bool := fun i => decide (i.val < 2 * s ∧ i.val % 2 = 1)
def Uw (s : ℕ) : Fin n → Bool := fun i => decide (i.val < 2 * s ∧ i.val % 2 = 0)
def zw : Fin n → Bool := fun _ => false
def cw (u : Fin n → Bool) : Fin n → Bool := fun i => !u i

lemma modn {x : ℕ} (h : x < 2 * n) : x % n = if x < n then x else x - n := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

section chainwords
variable {m : ℕ} (hn : n = 2 * m + 1)
include hn

lemma rot_V {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ m) : rot (Vw s : Fin n → Bool) = Bw s := by
  funext i
  have hi := i.isLt
  have e := rot_iter 1 (Vw s : Fin n → Bool) i
  simp only [Function.iterate_one] at e
  rw [e]
  simp only [Vw, Bw, decide_eq_decide]
  rw [modn (by omega)]
  split_ifs <;> omega

lemma rotA_V {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ m) :
    rot^[n - 2 * s] (Vw s : Fin n → Bool) = Aw s := by
  funext i
  have hi := i.isLt
  rw [rot_iter]
  simp only [Vw, Aw, decide_eq_decide]
  rw [modn (by omega)]
  split_ifs <;> omega

lemma rotU_V {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ m) :
    rot^[n - 2 * s + 1] (Vw s : Fin n → Bool) = Uw s := by
  funext i
  have hi := i.isLt
  rw [rot_iter]
  simp only [Vw, Uw, decide_eq_decide]
  rw [modn (by omega)]
  split_ifs <;> omega

lemma V_nonconst {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ m) : rot (Vw s : Fin n → Bool) ≠ Vw s := by
  rw [rot_V hn hs1 hs]
  intro h
  have := congrFun h ⟨n - 1, by omega⟩
  simp only [Vw, Bw] at this
  have h2 : (n - 1) % 2 = 0 := by omega
  simp [h2] at this
  omega

lemma adj_z_V1 : deBruijnAdj (zw : Fin n → Bool) (Vw 1) := by
  refine ⟨fun h => ?_, Or.inl ?_⟩
  · have := congrFun h ⟨n - 1, by omega⟩
    simp only [zw, Vw] at this
    have h2 : (n - 1) % 2 = 0 := by omega
    simp [h2] at this
    omega
  · intro i h
    simp only [zw, Vw]
    symm
    simp only [decide_eq_false_iff_not]
    omega

lemma adj_U1_z : deBruijnAdj (Uw 1 : Fin n → Bool) zw := by
  refine ⟨fun h => ?_, Or.inl ?_⟩
  · have := congrFun h ⟨0, by omega⟩
    simp [zw, Uw] at this
  · intro i h
    simp only [zw, Uw, decide_eq_false_iff_not]
    omega

lemma adj_U_A {s : ℕ} (hs1 : 2 ≤ s) (hs : s ≤ m) :
    deBruijnAdj (Uw s : Fin n → Bool) (Aw (s - 1)) := by
  refine ⟨fun h => ?_, Or.inl ?_⟩
  · have := congrFun h ⟨0, by omega⟩
    simp [Uw, Aw] at this
    omega
  · intro i h
    simp only [Uw, Aw, decide_eq_decide]
    omega

lemma adj_B_V {s : ℕ} (hs1 : 2 ≤ s) (hs : s ≤ m) :
    deBruijnAdj (Bw (s - 1) : Fin n → Bool) (Vw s) := by
  refine ⟨fun h => ?_, Or.inl ?_⟩
  · have := congrFun h ⟨n - 1, by omega⟩
    simp only [Bw, Vw] at this
    have h2 : (n - 1) % 2 = 0 := by omega
    simp [h2] at this
    omega
  · intro i h
    simp only [Bw, Vw, decide_eq_decide]
    omega

lemma adj_A_cA : deBruijnAdj (Aw m : Fin n → Bool) (cw (Aw m)) := by
  refine ⟨fun h => ?_, Or.inl ?_⟩
  · have := congrFun h ⟨0, by omega⟩
    simp [Aw, cw] at this
  · intro i h
    simp only [Aw, cw]
    by_cases h1 : i % 2 = 0
    · have : i < 2 * m := by omega
      simp [h1, this]; omega
    · have : (i + 1) % 2 = 0 := by omega
      simp [this]
      constructor <;> omega

end chainwords

lemma mem_G_iter {S : Finset (Fin n → Bool)} (u : Fin n → Bool) (j : ℕ) :
    rot^[j] u ∈ G S ↔ rot^[j] u ∉ S ∧ rot^[j + 1] u ∉ S := by
  simp [G, Function.iterate_succ_apply']

/-- One chain step: with a single gap on the orbit of V s, the gap pattern forces A s, B s. -/
lemma step {S : Finset (Fin n → Bool)} (hS : isIndependent S) {m s : ℕ} (hn : n = 2 * m + 1)
    (hs1 : 1 ≤ s) (hs : s ≤ m) (hf : f S (Vw s) = 1)
    (hV : (Vw s : Fin n → Bool) ∉ S) (hU : (Uw s : Fin n → Bool) ∉ S) :
    (Aw s : Fin n → Bool) ∈ S ∧ (Bw s : Fin n → Bool) ∈ S := by
  have hnc := V_nonconst hn hs1 hs
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hf
  have mem : ∀ j, j < n → rot^[j] (Vw s : Fin n → Bool) ∈ G S → j = g := by
    intro j hj hjG
    have : j ∈ (Finset.range n).filter (fun j => rot^[j] (Vw s : Fin n → Bool) ∈ G S) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hjG⟩
    rw [hg] at this
    exact Finset.mem_singleton.mp this
  have hA := rotA_V hn hs1 hs
  have hU' := rotU_V hn hs1 hs
  have hB := rot_V hn hs1 hs
  have ha : n - 2 * s + 1 = (n - 2 * s) + 1 := rfl
  constructor
  · by_contra hAS
    have g_a : g = n - 2 * s := by
      symm; apply mem _ (by omega)
      rw [mem_G_iter, hA, ← ha, hU']; exact ⟨hAS, hU⟩
    have h := alt hS hnc (n - 2 * s + 1) (2 * s - 1) (fun j h1 h2 hj => by
      have := mem j (by omega) hj; omega)
    rw [show n - 2 * s + 1 + (2 * s - 1) = n by omega, rot_iter_n, hU'] at h
    have : ¬ Even (2 * s - 1) := by rw [Nat.not_even_iff_odd]; exact ⟨s - 1, by omega⟩
    tauto
  · by_contra hBS
    have g_0 : g = 0 := by
      symm; apply mem 0 (by omega)
      rw [mem_G_iter, Nat.zero_add, Function.iterate_one, Function.iterate_zero_apply, hB]
      exact ⟨hV, hBS⟩
    have h := alt hS hnc 1 (n - 2 * s) (fun j h1 h2 hj => by
      have := mem j (by omega) hj; omega)
    rw [show 1 + (n - 2 * s) = n - 2 * s + 1 by omega, hU', Function.iterate_one, hB] at h
    have : ¬ Even (n - 2 * s) := by rw [Nat.not_even_iff_odd]; exact ⟨m - s, by omega⟩
    tauto

/-- Lichiardopol's chain: A s and B s lie in S for every 1 ≤ s ≤ m. -/
lemma chain {S : Finset (Fin n → Bool)} (hS : isIndependent S) {m : ℕ} (hn : n = 2 * m + 1)
    (hz : (zw : Fin n → Bool) ∈ S) (hf : ∀ s, 1 ≤ s → s ≤ m → f S (Vw s) = 1) :
    ∀ s, 1 ≤ s → s ≤ m → (Aw s : Fin n → Bool) ∈ S ∧ (Bw s : Fin n → Bool) ∈ S := by
  intro s hs1 hs
  induction s, hs1 using Nat.le_induction with
  | base =>
    apply step hS hn le_rfl hs (hf 1 le_rfl hs)
    · intro h; exact hS _ hz _ h (adj_z_V1 hn)
    · intro h; exact hS _ h _ hz (adj_U1_z hn)
  | succ s hs1 ih =>
    obtain ⟨hA, hB⟩ := ih (by omega)
    apply step hS hn (by omega) hs (hf (s + 1) (by omega) hs)
    · intro h
      have := adj_B_V hn (s := s + 1) (by omega) hs
      simp only [Nat.add_sub_cancel] at this
      exact hS _ hB _ h this
    · intro h
      have := adj_U_A hn (s := s + 1) (by omega) hs
      simp only [Nat.add_sub_cancel] at this
      exact hS _ h _ hA this

/-! Part 3: complement symmetry, the contradiction, and the counting theorem. -/

lemma cw_cw (u : Fin n → Bool) : cw (cw u) = u := by funext i; simp [cw]

lemma cw_injective : Function.Injective (cw : (Fin n → Bool) → (Fin n → Bool)) :=
  fun u v h => by rw [← cw_cw u, h, cw_cw]

lemma rot_cw (u : Fin n → Bool) : rot (cw u) = cw (rot u) := rfl

lemma rot_iter_cw (j : ℕ) (u : Fin n → Bool) : rot^[j] (cw u) = cw (rot^[j] u) := by
  induction j generalizing u with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, rot_cw, ih]

lemma shifts_cw {u v : Fin n → Bool} (h : shiftsTo u v) : shiftsTo (cw u) (cw v) := by
  intro i hi; simp only [cw]; rw [h i hi]

lemma adj_cw {u v : Fin n → Bool} (h : deBruijnAdj (cw u) (cw v)) : deBruijnAdj u v := by
  refine ⟨fun e => h.1 (by rw [e]), ?_⟩
  rcases h.2 with h2 | h2
  · left; have := shifts_cw h2; rwa [cw_cw, cw_cw] at this
  · right; have := shifts_cw h2; rwa [cw_cw, cw_cw] at this

def Sc (S : Finset (Fin n → Bool)) : Finset (Fin n → Bool) := S.map ⟨cw, cw_injective⟩

lemma mem_Sc {S : Finset (Fin n → Bool)} {u : Fin n → Bool} : u ∈ Sc S ↔ cw u ∈ S := by
  simp only [Sc, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨v, hv, rfl⟩; rwa [cw_cw]
  · intro h; exact ⟨cw u, h, cw_cw u⟩

lemma indep_Sc {S : Finset (Fin n → Bool)} (hS : isIndependent S) : isIndependent (Sc S) := by
  intro u hu v hv h
  rw [mem_Sc] at hu hv
  apply hS _ hu _ hv
  apply adj_cw
  rwa [cw_cw, cw_cw]

lemma f_Sc (S : Finset (Fin n → Bool)) (u : Fin n → Bool) : f (Sc S) u = f S (cw u) := by
  unfold f
  congr 1
  apply Finset.filter_congr
  intro j _
  simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, mem_Sc, rot_iter_cw, rot_cw]

/-- Lichiardopol's contradiction: both constants plus single gaps on all chain orbits. -/
lemma no_tight {S : Finset (Fin n → Bool)} (hS : isIndependent S) {m : ℕ} (hn : n = 2 * m + 1)
    (hm : 1 ≤ m) (hz : (zw : Fin n → Bool) ∈ S) (ho : cw (zw : Fin n → Bool) ∈ S)
    (hf : ∀ s, 1 ≤ s → s ≤ m → f S (Vw s) = 1 ∧ f S (cw (Vw s)) = 1) : False := by
  have h1 := (chain hS hn hz (fun s a b => (hf s a b).1) m hm le_rfl).1
  have hz' : (zw : Fin n → Bool) ∈ Sc S := mem_Sc.mpr ho
  have h2 := (chain (indep_Sc hS) hn hz'
    (fun s a b => by rw [f_Sc]; exact (hf s a b).2) m hm le_rfl).1
  rw [mem_Sc] at h2
  exact hS _ h1 _ h2 (adj_A_cA hn)

lemma fixed_const {u : Fin n → Bool} (h : rot u = u) : u = zw ∨ u = cw zw := by
  have hall : ∀ i : Fin n, u i = u 0 := by
    intro i
    have := congrFun (Function.iterate_fixed h i.val) 0
    rw [rot_iter] at this
    rw [← this]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]
  cases h0 : u 0
  · left; funext i; rw [hall, h0]; rfl
  · right; funext i; rw [hall, h0]; rfl

lemma rot_zw : rot (zw : Fin n → Bool) = zw := rfl
lemma rot_ow : rot (cw zw : Fin n → Bool) = cw zw := rfl

lemma zw_ne_ow : (zw : Fin n → Bool) ≠ cw zw := by
  intro h; have := congrFun h 0; simp [zw, cw] at this

lemma fix_set : Finset.univ.filter (fun u : Fin n → Bool => ¬ rot u ≠ u) = {zw, cw zw} := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_insert,
    Finset.mem_singleton]
  exact ⟨fixed_const, by rintro (rfl | rfl) <;> rfl⟩

lemma card_nonconst :
    (Finset.univ.filter (fun u : Fin n → Bool => rot u ≠ u)).card = 2 ^ n - 2 := by
  classical
  have h2 : (Finset.univ.filter (fun u : Fin n → Bool => ¬ rot u ≠ u)).card = 2 := by
    rw [fix_set, Finset.card_pair zw_ne_ow]
  have := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n → Bool))) (fun u => rot u ≠ u)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
  omega

lemma f_const {S : Finset (Fin n → Bool)} {u : Fin n → Bool} (h : rot u = u) (hu : u ∉ S) :
    f S u = n := by
  unfold f
  rw [Finset.filter_true_of_mem, Finset.card_range]
  intro j _
  rw [Function.iterate_fixed h, G, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, hu, by rwa [h]⟩

/-- The counting theorem: 2 |S| + c ≤ 2^n + 1 from a lower bound P on orbit gaps. -/
theorem count_bound {m c : ℕ} (hn : n = 2 * m + 1) (hm : 1 ≤ m) (P : (Fin n → Bool) → ℕ)
    (hP : ∀ S : Finset (Fin n → Bool), isIndependent S → ∀ u, rot u ≠ u → P u ≤ f S u)
    (hsum : n * c ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin n → Bool => rot u ≠ u), P u)
    (hsp : ∀ s, 1 ≤ s → s ≤ m → P (Vw s) = 1 ∧ P (cw (Vw s)) = 1)
    (S : Finset (Fin n → Bool)) (hS : isIndependent S) : 2 * S.card + c ≤ 2 ^ n + 1 := by
  classical
  set NC := Finset.univ.filter (fun u : Fin n → Bool => rot u ≠ u)
  set K := S.filter (fun u => rot u = u)
  have hgap : 2 * S.card + (G S).card ≤ 2 ^ n + K.card := gap_identity hS
  have hsf := sum_f S
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → Bool))
    (fun u => rot u ≠ u) (f S)
  have hNC : ∑ u ∈ NC, P u ≤ ∑ u ∈ NC, f S u :=
    Finset.sum_le_sum (fun u hu => hP S hS u (Finset.mem_filter.mp hu).2)
  have hK : K ⊆ {zw, cw zw} := by
    intro u hu
    rcases fixed_const (Finset.mem_filter.mp hu).2 with h | h <;> simp [h]
  have hKc : K.card ≤ 2 := (Finset.card_le_card hK).trans Finset.card_le_two
  have hzK : (zw : Fin n → Bool) ∈ K ↔ (zw : Fin n → Bool) ∈ S := by
    simp [K, Finset.mem_filter, rot_zw]
  have hoK : (cw zw : Fin n → Bool) ∈ K ↔ (cw zw : Fin n → Bool) ∈ S := by
    simp [K, Finset.mem_filter, rot_ow]
  have hKcard : K.card = (if (zw : Fin n → Bool) ∈ S then 1 else 0) +
      (if (cw zw : Fin n → Bool) ∈ S then 1 else 0) := by
    have : K = ({zw, cw zw} : Finset (Fin n → Bool)).filter (fun u => u ∈ S) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, K]
      constructor
      · rintro ⟨hu, hr⟩
        exact ⟨fixed_const hr, hu⟩
      · rintro ⟨h | h, hu⟩ <;> subst h <;> exact ⟨hu, rfl⟩
    rw [this, Finset.filter_insert, Finset.filter_singleton]
    by_cases hz : (zw : Fin n → Bool) ∈ S <;> by_cases ho : (cw zw : Fin n → Bool) ∈ S <;>
      simp [hz, ho, zw_ne_ow]
  have hconst : n * (2 - K.card) ≤
      ∑ u ∈ Finset.univ.filter (fun u : Fin n → Bool => ¬ rot u ≠ u), f S u := by
    rw [fix_set, Finset.sum_pair zw_ne_ow, hKcard]
    by_cases hz : (zw : Fin n → Bool) ∈ S <;> by_cases ho : (cw zw : Fin n → Bool) ∈ S
    · simp [hz, ho]
    · rw [f_const rot_ow ho]; simp [hz, ho]
    · rw [f_const rot_zw hz]; simp [hz, ho]
    · rw [f_const rot_zw hz, f_const rot_ow ho]; simp [hz, ho]; omega
  have hG : n * (c + (2 - K.card)) ≤ n * (G S).card := by
    rw [mul_add, ← hsf, ← hsplit]
    exact Nat.add_le_add (hsum.trans hNC) hconst
  have hG' : c + (2 - K.card) ≤ (G S).card := Nat.le_of_mul_le_mul_left hG (by omega)
  by_cases hk : K.card = 2
  · have hz : (zw : Fin n → Bool) ∈ S ∧ (cw zw : Fin n → Bool) ∈ S := by
      rw [hKcard] at hk
      by_cases hz : (zw : Fin n → Bool) ∈ S <;> by_cases ho : (cw zw : Fin n → Bool) ∈ S <;>
        simp [hz, ho] at hk ⊢
    by_contra hlt
    push Not at hlt
    have hGc : (G S).card = c := by omega
    have hsumeq : ∑ u ∈ NC, f S u = ∑ u ∈ NC, P u := by
      have : ∑ u ∈ NC, f S u ≤ n * c := by
        rw [← hGc, ← hsf, ← hsplit]; exact Nat.le_add_right _ _
      exact le_antisymm (this.trans hsum) hNC
    have hpt := (Finset.sum_eq_sum_iff_of_le
      (fun u hu => hP S hS u (Finset.mem_filter.mp hu).2)).mp hsumeq.symm
    apply no_tight hS hn hm hz.1 hz.2
    intro s hs1 hs
    have hv : (Vw s : Fin n → Bool) ∈ NC :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, V_nonconst hn hs1 hs⟩
    have hcv : cw (Vw s : Fin n → Bool) ∈ NC := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [rot_cw]; intro h; exact V_nonconst hn hs1 hs (cw_injective h)
    exact ⟨(hpt _ hv).symm.trans (hsp s hs1 hs).1, (hpt _ hcv).symm.trans (hsp s hs1 hs).2⟩
  · omega

/-- From the counting theorem to the independence number. -/
theorem indep_le {T : ℕ} (h : ∀ S : Finset (Fin n → Bool), isIndependent S → S.card ≤ T) :
    indepNum n ≤ T := by
  apply csSup_le
  · exact ⟨0, ∅, fun u hu => absurd hu (Finset.notMem_empty u), rfl⟩
  · rintro k ⟨S, hS, rfl⟩; exact h S hS

/-! Part 4: orbit-count lower bounds. Periodic extension of a word of length d. -/

def ext (d : ℕ) [NeZero d] (v : Fin d → Bool) : Fin n → Bool :=
  fun i => v ⟨i.val % d, Nat.mod_lt _ (NeZero.pos d)⟩

lemma ext_per (d : ℕ) [NeZero d] (hd : d ∣ n) (v : Fin d → Bool) :
    rot^[d] (ext d v : Fin n → Bool) = ext d v := by
  funext i
  rw [rot_iter]
  simp only [ext]
  congr 2
  rw [Nat.mod_mod_of_dvd _ hd, Nat.add_mod_right]

lemma ext_injective (d : ℕ) [NeZero d] (hd : d ≤ n) :
    Function.Injective (ext d : (Fin d → Bool) → (Fin n → Bool)) := by
  intro v w h
  funext i
  have := congrFun h ⟨i.val, by omega⟩
  simp only [ext, Nat.mod_eq_of_lt i.isLt] at this
  exact this

lemma ext_nonconst (d : ℕ) [NeZero d] (hd : d ≤ n) {v : Fin d → Bool} (hv : rot v ≠ v) :
    rot (ext d v : Fin n → Bool) ≠ ext d v := by
  intro h
  apply hv
  rcases fixed_const h with h1 | h1
  · have : v = zw := ext_injective d hd (by rw [h1]; rfl)
    rw [this]; rfl
  · have : v = cw zw := ext_injective d hd (by rw [h1]; rfl)
    rw [this]; rfl

/-- At least 2^d - 2 non-constant words of length n are fixed by rot^d (d ∣ n). -/
lemma card_periodic (d : ℕ) [NeZero d] (hd : d ∣ n) :
    2 ^ d - 2 ≤ (Finset.univ.filter
      (fun u : Fin n → Bool => rot u ≠ u ∧ rot^[d] u = u)).card := by
  classical
  have hdn : d ≤ n := Nat.le_of_dvd (NeZero.pos n) hd
  rw [← card_nonconst (n := d)]
  rw [← Finset.card_image_of_injective _ (ext_injective d hdn)]
  apply Finset.card_le_card
  intro u hu
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  obtain ⟨v, hv, rfl⟩ := hu
  exact ⟨ext_nonconst d hdn hv, ext_per d hd v⟩

lemma not_both {u : Fin n → Bool} {p q k : ℕ} (hp : rot^[p] u = u) (hq : rot^[q] u = u)
    (hk : k * p = q + 1) : rot u = u := by
  have h1 : rot^[k * p] u = u := by
    rw [mul_comm, Function.iterate_mul]; exact Function.iterate_fixed hp k
  rw [hk, Function.iterate_succ_apply', hq] at h1
  exact h1

/-- Prime-order case: one gap per non-constant orbit. -/
theorem prime_case {m c : ℕ} (hn : n = 2 * m + 1) (hm : 1 ≤ m) (hc : n * c ≤ 2 ^ n - 2)
    (S : Finset (Fin n → Bool)) (hS : isIndependent S) : 2 * S.card + c ≤ 2 ^ n + 1 := by
  apply count_bound hn hm (fun _ => 1) _ _ (fun _ _ _ => ⟨rfl, rfl⟩) S hS
  · intro S hS u hu
    exact f_ge hS hu (rot_iter_n u) (by rw [Nat.not_even_iff_odd]; exact ⟨m, hn⟩)
      (Nat.mul_one n).symm
  · rw [Finset.sum_const, smul_eq_mul, mul_one, card_nonconst]; exact hc

/-- Composite odd order n = p q = r t with proper divisors p, r: orbits of period p and r
carry extra gaps. -/
theorem composite_case {m c p q r t : ℕ} (hn : n = 2 * m + 1) (hm : 1 ≤ m)
    [NeZero p] [NeZero r] (hpq : n = p * q) (hrt : n = r * t)
    (hboth : ∀ u : Fin n → Bool, rot^[p] u = u → rot^[r] u = u → rot u = u)
    (hp : ¬ Even p) (hr : ¬ Even r) (hq : 1 ≤ q) (ht : 1 ≤ t)
    (hc : n * c ≤ (2 ^ n - 2) + (q - 1) * (2 ^ p - 2) + (t - 1) * (2 ^ r - 2))
    (hsp : ∀ s, 1 ≤ s → s ≤ m →
      rot^[p] (Vw s : Fin n → Bool) ≠ Vw s ∧ rot^[r] (Vw s : Fin n → Bool) ≠ Vw s ∧
      rot^[p] (cw (Vw s) : Fin n → Bool) ≠ cw (Vw s) ∧
      rot^[r] (cw (Vw s) : Fin n → Bool) ≠ cw (Vw s))
    (S : Finset (Fin n → Bool)) (hS : isIndependent S) : 2 * S.card + c ≤ 2 ^ n + 1 := by
  classical
  let P : (Fin n → Bool) → ℕ := fun u =>
    if rot^[p] u = u then q else if rot^[r] u = u then t else 1
  apply count_bound hn hm P _ _ _ S hS
  · intro S hS u hu
    have hodd : ¬ Even n := by rw [Nat.not_even_iff_odd]; exact ⟨m, hn⟩
    simp only [P]
    split_ifs with h1 h2
    · exact f_ge hS hu h1 hp hpq
    · exact f_ge hS hu h2 hr hrt
    · exact f_ge hS hu (rot_iter_n u) hodd (Nat.mul_one n).symm
  · set NC := Finset.univ.filter (fun u : Fin n → Bool => rot u ≠ u)
    have hpt : ∀ u ∈ NC, 1 + (q - 1) * (if rot^[p] u = u then 1 else 0) +
        (t - 1) * (if rot^[r] u = u then 1 else 0) ≤ P u := by
      intro u hu
      have hnc := (Finset.mem_filter.mp hu).2
      simp only [P]
      by_cases h1 : rot^[p] u = u <;> by_cases h2 : rot^[r] u = u
      · exact absurd (hboth u h1 h2) hnc
      · simp [h1, h2]; omega
      · simp [h1, h2]; omega
      · simp [h1, h2]
    have hs := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_boole, Finset.sum_boole, Finset.sum_const, smul_eq_mul, mul_one,
      card_nonconst, Finset.filter_filter, Finset.filter_filter] at hs
    have hP1 := card_periodic p (n := n) ⟨q, hpq⟩
    have hR1 := card_periodic r (n := n) ⟨t, hrt⟩
    simp only [Nat.cast_id] at hs
    have e1 := Nat.mul_le_mul_left (q - 1) hP1
    have e2 := Nat.mul_le_mul_left (t - 1) hR1
    omega
  · intro s hs1 hs
    obtain ⟨a1, a2, a3, a4⟩ := hsp s hs1 hs
    simp [P, a1, a2, a3, a4]

end A006946H1

-- Bit-mask certificate framework adapted from reductions/oeis-a006946.R2.H2.R1.lean
-- (namespaces DeBruijnBitCertificate and DeBruijnProjectModel), renamed.
namespace A6946Cert

private def chosen {n : ℕ} (mask : ℕ) (w : BitVec n) : Bool := mask.testBit w.toNat

private def successor {n : ℕ} (w : BitVec n) (b : Bool) : BitVec n :=
  BitVec.ofNat n (2 * w.toNat + b.toNat)

private def safeShift {n : ℕ} (mask : ℕ) (w : BitVec n) (b : Bool) : Bool :=
  successor w b == w || !chosen mask (successor w b)

private def edgeCheck {n : ℕ} (mask : ℕ) (w : BitVec n) : Bool :=
  !chosen mask w || (safeShift mask w false && safeShift mask w true)

private abbrev Certificate {n : ℕ} (mask : ℕ) (good : BitVec n → Bool) (start width count : ℕ) : Prop :=
  ((List.range' start width).all (fun i => good (BitVec.ofNat n i)) = true) ∧
  ((List.range' start width).countP mask.testBit = count)

theorem join {n mask : ℕ} {good : BitVec n → Bool} {start a b c d : ℕ}
    (left : Certificate mask good start a c) (right : Certificate mask good (start + a) b d) :
    Certificate mask good start (a + b) (c + d) := by
  constructor
  · rw [← List.range'_append_1, List.all_append, left.1, right.1]
    rfl
  · rw [← List.range'_append_1, List.countP_append, left.2, right.2]

theorem good_at {n mask count : ℕ} {good : BitVec n → Bool}
    (h : Certificate mask good 0 (2 ^ n) count) (w : BitVec n) : good w = true := by
  have hmem : w.toNat ∈ List.range' 0 (2 ^ n) := by simp [w.isLt]
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using (List.all_eq_true.mp h.1) w.toNat hmem

private def witness (n mask : ℕ) : Finset (BitVec n) :=
  (((List.range' 0 (2 ^ n)).filter mask.testBit).toFinset).image (BitVec.ofNat n)

theorem mem_witness {n mask : ℕ} {w : BitVec n} :
    w ∈ witness n mask ↔ chosen mask w = true := by
  constructor
  · intro hw
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hirange, hchoice⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
    have hlt : i < 2 ^ n := by simpa using hirange
    simpa [chosen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using hchoice
  · intro hw
    exact Finset.mem_image.mpr
      ⟨w.toNat, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨by simp [w.isLt], hw⟩),
       by simp [BitVec.ofNat_toNat]⟩

theorem witness_card {n mask count : ℕ} {good : BitVec n → Bool}
    (h : Certificate mask good 0 (2 ^ n) count) : (witness n mask).card = count := by
  have inj : Set.InjOn (BitVec.ofNat n)
      (↑(((List.range' 0 (2 ^ n)).filter mask.testBit).toFinset : Finset ℕ) : Set ℕ) := by
    intro x hx y hy hxy
    have lt {i} (hi : i ∈ ((List.range' 0 (2 ^ n)).filter mask.testBit).toFinset) :
        i < 2 ^ n := by
      simpa using (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt hx), Nat.mod_eq_of_lt (lt hy)] using
      congrArg BitVec.toNat hxy
  rw [witness, Finset.card_image_of_injOn inj,
    List.toFinset_card_of_nodup ((List.nodup_range').filter _)]
  exact List.countP_eq_length_filter.symm.trans h.2

theorem witness_safe {n mask : ℕ} (h : ∀ w : BitVec n, edgeCheck mask w = true)
    (w : BitVec n) (hw : w ∈ witness n mask) (b : Bool) :
    successor w b = w ∨ successor w b ∉ witness n mask := by
  have both : (safeShift mask w false && safeShift mask w true) = true := by
    simpa only [edgeCheck, mem_witness.mp hw, Bool.not_true, Bool.false_or] using h w
  cases b
  · simpa [safeShift, mem_witness] using (Bool.and_eq_true_iff.mp both).1
  · simpa [safeShift, mem_witness] using (Bool.and_eq_true_iff.mp both).2

end A6946Cert

namespace A6946Proj

open OMA.S_oeis_a006946 A6946Cert

private def readWord {n : ℕ} (w : BitVec n) (i : Fin n) : Bool := w.getMsbD i

theorem readWord_injective (n : ℕ) : Function.Injective (@readWord n) := by
  intro u v h
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  exact congrFun h ⟨i, hi⟩

private theorem successor_getMsbD {n : ℕ} (w : BitVec n) (b : Bool) (i : ℕ) :
    (successor w b).getMsbD i =
      if i + 1 < n then w.getMsbD (i + 1) else decide (i + 1 = n) && b := by
  have h : successor w b = (w.concat b).setWidth n := by
    apply BitVec.eq_of_toNat_eq
    simp [successor, BitVec.toNat_setWidth, Nat.mul_comm]
  rw [h, BitVec.getMsbD_setWidth]
  have hi : i + (n + 1) - n = i + 1 := by omega
  rw [hi]
  simp [BitVec.getMsbD_concat, show n - (n + 1) = 0 by omega]

private theorem shift_as_successor {n : ℕ} {u v : BitVec n}
    (h : shiftsTo (readWord u) (readWord v)) :
    successor u (v.getMsbD (n - 1)) = v := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [successor_getMsbD]
  by_cases hip : i + 1 < n
  · simpa [hip, readWord] using h i hip
  · have hlast : i + 1 = n := by omega
    have hi' : i = n - 1 := by omega
    rw [if_neg hip, hlast]
    simp [hi']

private def transported {n : ℕ} (S : Finset (BitVec n)) : Finset (Fin n → Bool) :=
  S.map ⟨readWord, readWord_injective n⟩

theorem independent_transported {n : ℕ} {S : Finset (BitVec n)}
    (h : ∀ w ∈ S, ∀ b, successor w b = w ∨ successor w b ∉ S) :
    isIndependent (transported S) := by
  intro a ha b hb hadj
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hb
  have noShift {x y : BitVec n} (hx : x ∈ S) (hy : y ∈ S)
      (hne : readWord x ≠ readWord y) (hs : shiftsTo (readWord x) (readWord y)) : False := by
    have eq := shift_as_successor hs
    rcases h x hx (y.getMsbD (n - 1)) with he | hn
    · exact hne (congrArg readWord (he.symm.trans eq))
    · rw [eq] at hn
      exact hn hy
  rcases hadj.2 with hs | hs
  · exact noShift hu hv hadj.1 hs
  · exact noShift hv hu hadj.1.symm hs

theorem indepNum_lower {n count : ℕ} {S : Finset (BitVec n)}
    (h : ∀ w ∈ S, ∀ b, successor w b = w ∨ successor w b ∉ S)
    (card : S.card = count) : count ≤ indepNum n := by
  have bound := OMA.R_oeis_a006946_R2.le_independence (independent_transported h)
  simpa only [transported, Finset.card_map, card] using bound

end A6946Proj

namespace A6946Low18

open A6946Cert

private def mask18 : ℕ := 0xb0ff0000fffff2ff0000000000f30000fffffffffffffffff7ff0030fffff3ff0000000000000000000000000000000000c00000fffff0ff0000000000f00000fffffffffffffffff3ff3bfffffff7fffffffffffffffffffbff23befffff3fff2ff0030fffffbff0000000000ff0000fffffffffffffffffbff00b2fffff3ff0000000000000000000000000000000000f00000f03000000000000000c000000000000000000000000000000000000000300000f3f030030000000000f0000000f30000fffff0ff0000000000300000fffffffffffffffff2ff0000fffff2ff0000000000000000000000000000000000300000ffff30f30000000000f00000fbffb2fffffffbffbfbb23f6f7ffb2b2fffffffffffffffff3ff3ebefffffffff3ff00f0fffffbff00f000f0f0ff00b0fbff3ef3fffffffff3ff00f3fbfff3fffffffffffffffffffffff3b2fffffffffffffffffffffffff3ff27f3fffffbfff2ff00f0fffffbff00b000b0b0ff00f0fffffffffffffffffaff00bffffff3fff3ff00b0fffff3ff0000000000ff0000fffffffffffffffff2ff00f3fffffbff0000000000000000000000000000000000f30000fffff3ff0000000000f30000f3ff2fbefffffbfffeff36f2feffb2f3fffffffffffffffff2ff3bf2fffff3fff3ff00b0fffff3ff00000000f0ff00b0fffffffffffffffff3ff00bbffffffff0030000030f30000000000000030000030003030f3f000c300c0000030f330f30000000000000000000000000000000000f00000f0033003000000000000000000f00000ffff00ff0000000000300000ffff00ffffff00ff00ff0000ffff30ff00300000f00300f0000000000000000000f00000ffff00f00030000000f00000000000000000000000000000000000000000000000f030f300000000000000000000000000000000000000000000000000f00000f3c000f0000000000030000000f30000ffff00ff0000000000300000ffff30ffffff30ff30ff0000ffff00ff0000000000000000000000000000000000330000ffff30000000000000f0000000f00000ffff30ff0000000000f00000fffffffffffffffff2ff0000ffffffff0000000000000000000000000000000000f30000ffff00f00000000000300000fffffffffffffffff3ff3ab3fffff7fffffffffffffffffff3fffeb2fffff3fff6ff0030fffff3ff0000000000f00000fffffffffffffffff2ff00b0fffffbff00f00000f3003003000000000030000000030000f0c300f30003000030f300f00000000000000000000000000000000000f30000f03000f30000000000f0000000f00000ffff30ff0000000000f00000ffffffffffffffff00ff0000ffff30ff0000000000000000000000000000000000f00000ffff30300000000000000000f3ff00f0fffff3ff00b000f0f0ff00f0fffffffffffffffffaff00bffffffbfff0ff00b0b0fbf0f000b000b0f0ff00f0b0fb00f0fffff6ffb0fb00f0f0ff00b0fffffffffffffffff7fff3ffffffffffffffffffffffffffffffbffbfffff7ffffff00f0ffffffff00b000b0b0ff00f0ffffffffffffffffffff00fffffffffffbff00b0fffffaff0000000030ff0000b2ffb3b6fffff2fff3ff00fbfffff6ff0000000030fb00000000000030fb0000b0fb0000fffff2ff0000000030ff0000f7ff00b0fffff3ff00b000f0f0ff00b0fffffffffffffffff7ff00fafffff2ffb3ff00f0b3fff3ff00000000b0fb00b0f2ff00b6fffff3ffbbff00f2f2fff3f2fffff3fffffffbffffff73fffffffbfffffffffffffffffff7fffffffffff3ffffff00f0ffffffff00b000b0b0ff00f0fffff7fffffff7fff7ff00fff3fffffffffffffffffffffffffffff3fffffbfffffffffffffffffffffff3fbfffff3ffffff00b0ffffffff00f000f0f0ff00f0fffffffffffffffff7ff00fffffffffffeff00b0ffffffff0000000030ff0000fffffffffffffffff3ff00ffffffffff0000000030ff00000000000030ff0000f0ff0000fffff3ff0000000030fb0000fffffff3fffffffffffff7f3fffffffffffffffffffffffffffffbf3fffffffff7ff00b0ffffffff00000000f0ff00f0ffffffffffffffffffff00fffffffffff2ff00f0fffff3ff0000000030fb0000fffffffffffffffff6ff00f2fffff3ff0000000000000000000000000000000000f30000fffffaff0000000000000000fffffffffffffffffafff6b3fffff3fffffffffffffffffff7ff2ef2fffff7fffeff00b0fffff3ff00000000b0ff00b0fffffffffffffffff2ff00b2ffffffff0000000000000000000000000000000000f00000f03330f00000000000c000000000000000000000000000000000000000f00000000330f30000000000f0000000c30000fffff0ff0000000000f00000fffffffffffffffffeff0030fffff2ff0000000000000000000000000000000000f30000ffff30ff0000000000300000f2ff00b0fffffeff00f000f0f0ff00b0fffffffffffffffffeff00b3fffffbfff2ff00f0fffff2ff00b000f0f0ff00f0f3ff00b0fffffbfff0ff00f0b0ff00f0fffffffffffffffffffffffffffffffffffffffffffffffff7fffff3fffffffff3ff00f0fffff3ff00f000b0f0ff00b0fffffffffffffffff3ff00f2fffff7fff2ff00f0fffff6ff0000000030ff0000fffffffffffffffff2ff00f2fffff3ff00000000000000000000000000000000b0fb0000fffff3ff0000000030fb0000faff36f2fffff2fffeff6ff7f3ffbaf3fffffffffffffffff7ff32b2fffff2fff3ff00b0fffffeff00000000b0ff00b0f2fff7fffffffafff3ff00bffffffaff00f00000ffff00ff0000000000f00000ffff30ffffff00ff00ff0000ffff00ff0000000000000000000000000000000000330000ffff3000000000000030000000ff0000ffff30ff30ff003000ff00ffffff30ffffff30ff00ff0000ffff00ff30ff0030ffff00ff0000000000c3000030ff0030ffff00ff00ff0000ffff30ff0000000000000000000000000000000000c0000000f0000000000000000000000000000000000000000000000000000000000000300000300000000000c0000000000000ffff00ff0000000000000000ffff30ffffff30ff30ff0000ffff00ff0000000000000000000000000000000000000000ffff0000000000000000000000300000ffff30ff0000000000330000fffffffffffffffff0ff0000fffff3ff30f3000030f030c30000000000f3000000f00000ffff00300000000000c30000fffffffffffffffff0ff0030fffff3fffffffffffffffffff0ff0030fffff3ff30ff0030fffff3ff0000000000f30000fffffffffffffffff0ff0000fffff3ff00c00000ffff30ff0000000000f00000ffff30ffffff00ff00ff0000ffff30ff0000000000000000000000000000000000c00000ffff00330000000000f3000030f00000ffff00ff30f0000000f00000ffffffffffffffff30ff0030ffff30ff00f30000ffff30c30000000000f0000030300000ffff00f300f3000000f000f30000000000f00000000000000030000000000000c0f0000000000000003000000000000000000000000000000000000000c00000000000000000000000f0000000000000ffff00ff0000000000000000ffff30ffffff30ff30ff0000ffff00ff0000000000c000000000000000c0000000c00000ffff000000f00000000000000000000000000000000000000000000000000000000000f00000000000300000000000000000000000000000000000000000000000f000300000000000f0000000000000ffff30ff0000000000000000ffff00ffffff00ff00ff0000ffff00ff0000000000000000000000000000000000c00000ffff0000000000000000000000030000ffff30ff0000000000000000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000f00000ffff00000000000000000000fffffffffffffffff0ff0000fffff3fffffffffffffffffff0ff0000fffff3ff00ff0000fffff3ff0000000000f00000fffffffffffffffff0ff0030fffff3ff00000000000000f000000000000000000000000000c000f000000000000000000000000000000000000000000000000000000000003000f0000000000000000000c00000ffff30ff0000000000000000ffffffffffffffff00ff0000ffff00ff0000000000000000000000000000000000000000ffff0000000000000000000000f30000ffff00ff0000000000f00000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000c30000ffff00f30000000000f00000fffffffffffffffffbfffbffffffffffffffffffffffffffffff3ffbfffff3fffbff0030fffff3ff0000000000330000ffffffffffffffffffff00ffffffffff000000000000000000000000000000000033000000c330f00000000000f000000000000000000000000000000000000000c00000f30300f30000000000c0000000030000ffff30ff0000000000f00000ffffffffffffffff30ff0000ffff30ff0000000000000000000000000000000000f30000ffff30f30000000000000000ffff3ffffffff7fff7ff7ff3fffff3fffffffffffffffffff7ffb3fffffffbffffff00b0fffff7ff00b000f0f0ff00f0fffffffffffff3ffffff00fff3fffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffbfbfffff7fff3ff00f0ffffffff00f000f0b0ff00f0fffffffffffffffffbff00f7fffff3fff6ff0030ffffffff0000000000ff0000ffffffffffffffffffff00fffffffbff0000000000000000000000000000000000030000fffff0ff0000000000f30000f7fffffbfffffffff7fff3ffffffffffffffffffffffffffffff3fffffffffffffff0030ffffffff00000000b0ff0000ffffffffffffffffffff00ffffffffff00f30000ffff30ff0000000000030000ffff00ffffff00ff00ff0000ffff30ff0000000000000000000000000000000000030000ffff30f0000000000030000000f30000ffff00ff0000000000f30000ffff30ffffff00ff00ff0000ffff00ff00f00000ffff30ff000000000030000000ff0000ffff00ff30ff0000ffff00ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000f0000000000000000000f00000ffff00ff0000000000f00000ffff00ffffff30ff00ff0000ffff30ff0000000000000000000000000000000000f00000ffff00f30000000000c0000000f30000ffff00ff0000000000c30000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000f30000ffff00f30000000000f00000fffffffffffffffff7fffffffffffbfffffffffffffffffffbff3fffffffffff30ff0030fffff3ff0000000000f00000fffffffffffffffff0ff0030fffff3ff00330000f0c300f30000000000f3000000030000c30000c000f00000303300f00000000000000000000000000000000000c00000f0f330f30000000000f3000000f00000ffff30ff0000000000030000ffffffffffffffff30ff0000ffff30ff00f3000000c00000000000000033000000f00000ffff30000000000000330000b0ff0030ffffffff0000000030fb0000fffffffffffffffff2ff0030fffff3ff0000000030ff00000000000030fb000030ff0000fffff0ff0000000030ff0000fffffffffffffffff3ff3ebffffff7fffffffffffffffffff7ff3bb3fffffffff7ff0030fffff7ff0000000030ff0030fffffffffffffffff7ff00b6ffffffff30fb0000bbffb0ff0000000030fb000030ff0000fbfbf0fb30ff000030fb00000000000030ff00000000000030fb000030fb0000fffbf0fb0000000030ff000030ff0000fffff0ff0000000030ff0000fffffffffffffffffaff0030ffffffff30ff000030fb30bb0000000030ff000030ff0000ffffb0fb0000000030fb0000fbffa7f3ffffffffbbbfaef2fffffefbfffffffffffffffffbff73fffffffffff7ff00b3fffffbff00b300b2f3ffc0f3f3ff37f6fffff3ffffffc0fff3fffffffffffffffffffffff7fff7f3fffff3fffffffffffffffffffbff3fbffffffbffffffd0fbffffffffa0b35bfef2ff00b6ffffffffffffffffffff08fffffffbffffff1ff3ffffffff0000000030ff0000fffffffffffffffff7ffc5b2fffff3ff0000000030fb00000000000030ff000030ff0000fffff3ff0000000030fb0000feff3afbffffffffffff73b2f3fff3f3fffffffffffffffff3ff73fafffffffff3ffd0f3fffffbff00000000f3ff40bffffffffffffffffffaff96fefffffbfff0fb0030fffbfbfb0000000030ff0000f2fbb7bbffffb7fbb2fb0030ffffb3fb0000000000000000000000000000000000ff0000fbfbf0ff0000000000f00000f0ff0030fffffffff0bb0030b0fb0030fffffafffffff3fff2ff0030fffffaffb0ff0030fbffb6fb0000000030ff0030f3ffffb2fffff7ffbafb0030bffffbfb0000000000000000000000000000000000fb0000fffbf0ff0000000000f000000000000000000000000000000000000000ff0000fbffb0ff0000000000f0000030fb0000ffffb0ff0000000000f00000fffffefffffff2ffb3ff0030ffffb3ff0000000000000000000000000000000000ff0000ffffb0fb0000000000f00000f0fb0030ffffb3ff0000000030fb0000fffffffffffffffff2ff0030fffff3ff0000000030ff00000000000030ff000030fb0000ffffb0ff0000000030fb0000fffffffffffffffff6ffe3fbfffff3ffffffffffffffffffffff36fefffff7ffffff0030fffff3ff0000000030fb0030fffffffffffffffffeff00f0fffffbff30ff0030fbfbb0ff0000000030fb000030ff0030fbfbb0ff30ff0030beffb0fb0000000000000000000000000000000030fb0000fbffb0fb0000000030fb000030ff0030ffffb0ff0000000030ff0030fffffffffffffffffbff0030fffffaff30ff003030ff30fb0000000030ff003030ff0030fffff0ff3030003030fb0030f6ff03f3fffffbff20f300fff2ff20f6ffffffffffffffffffff00fefffff7ffb2fb0cb2b3ffffff00f300b7befb03fbbefb0bf3fffffefffaffc0bbbfff02bbffffffffffffffffffff3ffffffffffffffffffffffffffffffffff3fffff7ffffff00b2ffffffffc0ffdef3f3ff00f3ffffffffffffffffffff00ffffffffffffff3cb3fffff3ff0000000030ff0000fefff2bffffffefff3ff00b3fffff7ff0000000030ff00000000000030ff0000f0ff0000fffff2ff0000000030fb0000f3ffc0f3fffffeff03b70afbbefb0cf2fffffffffffffffff3ff00bffffff3fff7ff0ffbb6fbf3ff00000000f3ff18fafffb00fffffffbfff3ff0dfef3fff3f3ffffb3fbfffffbffffff37f7fffffbfffffffffffffffffff3fffff3fffffbffffff83ffffffffff1ff307f7ffff00b3fbffffffffffffffffff90fffffffffffffffffffffffffffffffff3fffffffffffffffffffffffffffff7fbffffffffffff30faffffffff00f600ffb3fff0fffffffffffffffffff3ff00fffffff7fff7ff01f7fffff7ff0000000030ff0000fffffffffffffffff3ffd0fffffff7ff0000000030fb00000000000030ff0000f0fb0000ffffffff0000000030ff0000fffffffffffffffff3fff7f3ffffffffffffffffffffffffffffffffffffffffffff00ffffffffff00000000f3ff37b3ffffffffffffffffffff00f3ffffffffffff00f0fffff7ff0000000030fb0000fffffffffffffffff3ff0ff3fffff7ff0000000000000000000000000000000000fb0000fffffbff0000000000f00000fffffffffffffffffffff2fafffffffffffffffffffffffff2fff3f6fffff7ffffff00f7ffffffff00000000ffff50f3ffffffffffffffffffff03f2fffffbff0000000000000000000000000000000000ff0000ffffb0fb0000000000f000000000000000000000000000000000000000fb0000fffbb0ff0000000000f0000030ff0000fffff0ff0000000000f00000fffffffffffffffffeff0030fffff3ff0000000000000000000000000000000000fb0000ffffb0ff0000000000f00000ffff0bf2fffff3ff2cbe38b7f3ff00f7fffffffffffffffffaff0efbfffff3fff3ff00f2fffffeff1bff00f7f3ff00fff3ff0ffbfffffffff3bf3cb2f2ff03ffffffffffffffffffffffffffffffffffffffffffffffffffffffb7f7fffffffffefffef6ffffffffc0ffe0fff3ff00fffffffffffffffffff3ff14f3fffff3fff3ff00f3fffff3ff0000000030ff0000fffffffffffffffff3ff0bfffffff3ff00000000000000000000000000000000f0ff0000fffff3ff0000000030fb0000ffff7ff3ffffffffffffbff6f3ffffb3fffffffffffffffffaffa2fbfffff7fffeffc5fffffffaff00000000b2ff00f3f3fffffffffff3ffffff00fbfffff3ffb0fb0030fffff6ff0000000030ff0000fffffffffffffffffeff0030fffff3ff0000000000000000000000000000000000fb0000ffffb0ff0000000000f00000fffffffffffffffff3ff23bbfffff3fffffffffffffffffff2ffefb2fffff3fff7ff0030fffff3ff0000000030fb0030fffffffffffffffff3ff00b3fffffbff00000000000000000000000000000000003000000030000000000000000000000000000000000000000000000000000000000000f00000300000000000f0000000300000ffffb0ff0000000000f00000fffffffffffffffff3ff0030ffffb3ff0000000000000000000000000000000000000000ffff00000000000000000000bbfb3bb3fffff3ffb3fa23f6f2ffb3b3fffffffffffffffff3fff7b2fffff3ffb2ff00f0bfffb2ff00b000b0f0fb00f0befb32bbffffb2fff3bb00b3b6fbb3f2ffffffffffffffffffff32b7fffff3fffffffffffffffffffaff2ef3fffff7fff3ff00b0fffff7ff00f000f0f0fb00f0fffffffffffffffffbff00f2fffffffffeff00f0fffffeff0000000030fb0000fffffffffffffffff7ff00f6fffff7ff0000000000000000000000000000000030ff0000ffffb2ff0000000030fb0000f7ff22b3fffff7fffeff36b2fbffb2f7ffffffffffffffffffff32befffffffffeff00f0fffff3ff00000000b0ff00f0fffffffffffffffff6ff00b6ffffffff00000000f00000000000000000c0000000c00000c00000f00000000000f000000000000000000000000000000000000000c0000030f00000000000000030000000000000ffff30ff0000000000c00000ffff30ffffff00ff00ff0000ffff00ff00000000000000000000000000f0000000000000ffff000000f00000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000003000300000000000c0000000f00000ffff00ff0000000000000000ffff00ffffff00ff30ff0000ffff00ff0000000000000000000000000000000000300000ffff00c00000000000f0000000c30000ffffb0ff0000000000000000fffffffffffffffffaff0000fffff3ff0000000000000000000000000000000000000000ffff00000000000000300000fffffffffffffffff2ff33befffffbfffffffffffffffffff2ff23b7fffff3fff2ff0030fffff3ff0000000000ff0000fffffffffffffffff2ff00b0fffff3ff00c0000000000030000000000000000000c0000000f0000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000ffffb0ff0000000000000000ffffffffffffffff30ff0000fffff3ff0000000000000000000000000000000000000000ffff00000000000000000000f3ff00f0fffff3ff0000000030fb0000fffffffffffffffff2ff00b0fffff7ff0000000030ff00000000000030ff000030fb0000fffff2ff0000000030ff0000ffffffffffffffffffff3fffffffffffffffffffffffffffffffbff3fffff7ffffff00f0ffffffff00000000f0fb00f0fffffffffffffffffbff00f7fffffffffbff00f0fbffb3fb0000000030ff0000f7fffefbfffff2fff2ff00b0bafbb3fb0000000030fb00000000000030fb000030fb0000fbfbf3fb0000000030ff0000beff00f0ffffb3ff0000000030fb0000fffffffffffffffff2ff00b0fffff2ff30ff000030fb30ff0000000030ff000030fb0000ffffbbff0000000030fb0000f7ff3ffffffff7fff7fffff3fffffffffffffffffffffffff3fff3fbfffff3ffffff40f7fffff3ffb2f328fbf3ffe0b6fffffff3ffffffffffff84fffbfff7fffffffffffffffffffffffffbfffffffffffffffffffffffffffff7fffffff7fffbff00f3ffffffff00f20ef7b2ff00fefffffffffffffffff3ff35fffffff3fff3ff00f0ffffffff0000000030ff0000fffffffffffffffffbff00fffffff3ff0000000030fb00000000000030fb000030fb0000fffff3ff0000000030ff0000ffff3ffffffffbffffff7bfff7ffffffffffffffffffffffffff77fffffffffff3ff00b0ffffffff00000000f0ff00f0ffffffffffffffffffff00fbfffff7ffb7fb00f0ffffb3ff0000000030fb0000ffffb6ffffffb7ffbaff00f0fffff2ff0000000000000000000000000000000000fb0000ffffbaff0000000000f00000f2fbf7feffffb3fffeff62f3fafff7befffff3fffffff3fff7ff22f2fffff3ffb2ff00b0fffff3ff00000000b0ff00b0b6ffb6f2ffffb2fffeff00f0ffffbfff0000000000000000000000000000000000c000000000000000000000003000000000000000000000000000000000000000300000f0000000000000000000000030fb0000fffff0ff0000000000f00000ffffb2ffffffb3ffb3ff0030fffffeff0000000000000000000000000000000000fb0000ffff30ff0000000000f00000bbfb00b0ffffb2ff00b000f0b0ff00b0fffffffffffffffffbff00f0fffffbfff3ff00b0f3fff3fb00b000b0b0fb00f0f3ff00f0fffff3ffb0bb00b0f0fb00b0fffffffffffffffff7fffffffffffbfffffffffffffffffff7fffff7fffff7fff7ff00f0fffff3ff00b000b0b0fb00f0fffffffffffffffff7ff00f0fffff3fff7fb00f0ffffbaff0000000030ff0000f3fff3b3ffffb3ffffff00f0fbffb6ff0000000000000000000000000000000030fb0000fffff3ff0000000030ff0000f3ff00b0fffff7ffbfbb00b0f3ffbabeffffffffffffffffb7ff00b0ffffb7fffbfb00b0fffbfefb00000000f0fb00f0f3fbbbbbfffff3ffb3fb00b0f2fbbbbf30ff0000fffff0ff0000000000000000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000f30000fffff0ff0000000000f00000fffffffffffffffff0ff0000fffff3fffffffffffffffffff0ff0030fffff3fff0ff0000fffff3ff0000000000ff0000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000f00000f00330000000000000c000000000000000000000000000000000000000c00000f03030f0000000000000000000c00000fffff0ff0000000000c00000fffffffffffffffff0ff0000fffff0ff0000000000000000000000000000000000c00000ffff30c30000000000000000f0ff0030fffff3ff3030000030ff0000fffffffffffffffff0ff0030fffff3fff0ff0000fffff3ff0030003000ff0030f0ff0000fffff3fff0ff0030f3fff3fffffffffffffffffff0ff0000fffff3fffffffffffffffffff0ff0030fffff3fff0ff0030fffff3ff0000003000ff0030fffffffffffffffff0ff0000fffff3fff0ff0000fffff3ff0000000000ff0000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000330000fffff0ff0000000000000000f0ff0000fffff3fff0ff0030f0ff3030fffffffffffffffff0ff0000fffff3fff0ff0000fffff3ff0000000030ff0030fffffffffffffffff0ff0030fffff3ff0030000033c000f0000000000000000030303000330300f300000000000300300000000000000000000000000000000000300000c0f00000000000000000000000c00000ffff30f00000000000300000ffff30f0ffff30f300f000000fff00f000f00000f0c000c30000000000f00000000000000fff000000f00000000000000000000000000000000000000000000000c0000000c000f00000000000f000000000000000000000000000000000000000300000f00030000000000000300000000000000cff0030000000000000000033ff30f0cc30000300f30000ffff30c30000000000000000000000000000000000000000ff3f0000000000000030000000000000fc0000f00000000000000000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000c000000fcc30f30000000000f00000fffffffffffffffff0ff0030fffff3fffffffffffffffffff0ff0000fffff3fff0ff0000fffff3ff0000000000f00000fffffffffffffffff0ff0030fffff3ff00030000f0330030000000000000000000000000c0f030f300f0000000f000f00000000000000000000000000000000000f00000c0f00033000000000000000000f000000cff00f00000000000300000ffffffffffffffff00f00000cfff300000000000000000000000000000000000003300003cc30003000000000030000000ff0030fffff0ff0000003000300030fffffffffffffffff0ff0000fffff3ff00f3003030c030300000000030c0003030f30030fffff0ff0000000030f00030fffffffffffffffffffff3fffffffffffffffffffffffffffffffffbfffff7ffffff0000ffffffff0030003000ff0000ffffffffffffffffffff00ffffffffff00ff0000fffff0ff000000000000000000ff3030fffff0ff30ff0030fffff0ff00000000003300000000000000f0000000f30000fffff0ff000000000033000030ff0000fffff0ff0030000030c30030fffffffffffffffff0ff0000fffff0ff00f00000000030f30000000000c0000030330030fffff0ff3000000000300030f7fff3fffffffbfff7ff3ffff7fffffffffffffffffffffffffffffffffff7ffffff0030fffffbff0000003000ff0000fffffffffffff7fff7ff00fff3fffffffffffffffffffffffffffff3fffffbfffffffffffffffffffffff7fffffff3ffffff0000ffffffff0030000030ff0000fffffffffffffffff3ff00fffffffffff0ff0030fffff7ff0000000030ff0000fffffffffffffffff7ff00fbfffff7ff00000000000300000000000000f3000030f00000fffff0ff0000000030f00000fffffff3fffffffff7fff3fbf7fffffffffffffffffffffffffffffbfffffffff3ff0000ffffffff0000000030ff0030ffffffffffffffffffff00fbffffffff00ff0030fffff0ff0000000030f00000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000f30000fffff0ff0000000000f00000fffffffffffffffff0ff0000fffff3fffffffffffffffffff0ff0000fffff3fff0ff0030fffff3ff0000000030ff0000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000c3000003f000300000000000f000000000000000000000000000000000000000000000f0c300030000000000c0000000000000fffff0ff0000000000f00000fffffffffffffffff0ff0030fffff0ff0000000000000000000000000000000000030000ffff00ff0000000000300000f0ff0000fffff0ff0030003030ff0000fffffffffffffffff0ff0030fffff3fff0ff0000fffff0ff0030003030ff0000f0ff0000fffff0ff3003000030ff0030fffffffffffffffffffffffffffffffffffffffffffffffff3fffff3fffffffff0ff0030fffff3ff0030000030ff0030fffffffffffffffff0ff0030fffff3fff0ff0000fffff0ff0000000030ff0000fffffffffffffffff0ff0000fffff0ff0000000000000000000000000000000000300000fffff0ff0000000000330000f0ff0000fffff0fff0ff0000f0ff0030fffffffffffffffff0ff0000fffff0fff0ff0000fffff0ff0000000000ff0000f0fff0fffffff0fff0ff0030fffff0ff00c30000fff000f00000000000300000f3ff00f0ffff000000f30000f3ff00c30000000000000000000000000000000000000000ffff00030000000000c0000030f30030ff0f30f330f0000000000000ffff00f0ffff30c030030030fff0003030030030ff3000f00000000000030000003300000fff303030000000fff330300000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000000000f00000000000c0000000000000ffff30f300000000000000000fff00000c0300f000f00000ffff00f00000000000000000000000000000000000000000ffff0000000000000000000000000000f00f30f00000000000f00000fffffffffffffffff0ff0000fffff3ff0003000000f33000000000000003000000f00000ffff30f00000000000c00000fffffffffffffffff0ff0000fffff3fffffffffffffffffff0ff0000fffff3ff00ff0000fffff3ff0000000000f30000fffffffffffffffff0ff0030fffff3ff00f000000fff00f00000000000030000fff030c0ff33003030030030ff0f00f30000000000000000000000000000000000f00000ffff30000000000000f0000000c00000ff00003030c3003000f00000ffffffffffffffff00f00000fc3f003300000030ffff0000000000000030000000f00000ff0c000300f0000000f000f00000000030f00030000000000030000000000000f0c000c000000000003000000000000000000000000000000000000000f00000000000f00000000000300000000000003ff000000000000000000000fc0000f0ffc000c000000000ffff30f000300000000000000000000000000000000000003cff000000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000c00030000000000000000000000000f0ff00330000000000000000ffff00c3ffff000030f0000000ff00000000000000000000000000000000000000f00000ffff00000000000000c0000000c00000fffc00c00000000000c00000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000f000000cff00000000000000c00000fffffffffffffffff0ff0030fffff3fffffffffffffffffff0ff0000fffff3ff00ff0030fffff3ff0000000000000000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000f0000000c000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff00000000000000000000ffffffffffffffff00f00000f0c030f00000000000000000000000000000000000000000ffff00f0000000000000000000000000ffff00ff0000000000c00000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000f00000ff0000f00000000000c00000ffffffffffffffffffff3bffffffffffffffffffffffffffffffbffffffff3fffbff0030fffff7ff0000000000300000ffffffffffffffffffff00ffffffffff000000000000000000000000000000000000000000f3003300000000000000000000000000000000000000000000000000f3000000f000c30000000000c0000000000000ffff00c00000000000000000ffffffffffffffff00000000ccff00f00000000000000000000000000000000000000000fff000f30000000000300000f7fff3fffffff7fff7fffff7fffff3fffffffffffffffffff7ffb3fffffff3ffffff0000fffff3ff0000000030ff0030fffffffffffff3ffffff00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb7fffffff7fffbff0030ffffffff0000003030ff0000ffffffffffffffffffff00f7fffff7fff0ff0000ffffffff0000000000ff0000ffffffffffffffffffff00fffffffbff0000000000000000000000000000000000030000fffff0ff0000000000f00000f7ff3ff3fffffffff7ff33fff7ffffffffffffffffffffffffff3ffffffffffff7ff0030ffffffff0000000030ff0000ffffffffffffffffffff00fbffffffff00000000ff3000f30000000000f00000f30f3003f03f30c000f00000ffff00c00000000000000000000000000000000000330000ff0300300000000000f0000000f00000ffff00f30000000000030000fc300000ffff00c000f00000ffff000000f00000ff000030000000000000000000f03000f00f30f300f30000fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030c000c0000000000000000000030000000300c300000000000000000fff000003ff000000f00000ffff00000000000000000000000000000000000000f00000fccf00f00000000000f0000000f00000ffff00f00000000000f00000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000f00000ff3000000000000000f00000fffffffffffffffff3fffffffffffffffffffffffffffffffbffffffffffffff00ff0000fffff3ff0000000000f00000fffffffffffffffff0ff0030fffff3ff00000000c00000f0000000000000000000000000300000c300f00000000030f0000000000000000000000000000000000033000033f300300000000000c00000000300000fcc00000000000000330000ffffffffffffffff30f30000ffff00f000f00000000000000000000000f0000000000000ffff00300000000000f0000030ff0030fffff0ff0000000000c30000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000030000fffff0ff0000000000f00000fffffffffffffffff2ff36f3fffff3fffffffffffffffffff7ff3bb2ffffffffffff0030fffffbff0000000030ff0000ffffffffffffffffffff00befffff7ff0000000000000000000000000000000000f00000f3f030300000000000f000000000000000000000000000000000000000f30000030030f30000000000f0000000c00000fffff0ff0000000000f00000fffffffffffffffff0ff0030fffff0ff0000000000000000000000000000000000f00000ffff30f00000000000300000ffffeff3fffff3ffbfbffff2fffff2f2ffffffffffffffffffff7bf7ffffffffffffb0bbfffffbff00f300b3f3ffa3f3ffff32f6fffffffffeff00fff3fffffffffffffffffffffff2fff7b2fffff3fffffffffffffffffff3ffb7bffffff3ffffffccf3ffffffff00f370feb2ff00b3ffffffffffffffffffff00fefffff7fff3ff10f3fffff7ff0000000030ff0000fffffffffffffffffbff00feffffffff0000000000000000000000000000000000f00000fffff0ff0000000030f00000f7ffefb7fffffffffbffb3f3f2fffff3fffffffffffffffff3ff7bfafffffffff3ffd0f3fffff3ff00000000f7ff00bfffffffffffffffffffffdcbefffff3ff30300030f03030f00000000000f0000030f00033f3f000c300f3000030f030f00000000000000000000000000000000000f0000000c030f30000000000f0000030f30000ffff00ff3000000030f30000ffff30ffffff30ff00ff0030ffff00ff30030030f0f330300000000030f3000000f03030ffff30f030c3003030f000f30000000000000000000000000000000000000000f0f330c00000000000f000000000000000000000000000000000000000330000f30300f00000000000c0000000f00000ffff30ff0000000000c00000ffff00ffffff00ff00ff0030ffff00ff0000000000000000000000000000000000300000ffff00f3000000000000000000030000ffff00ff0000000000030000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000c00000ffff00c30000000000c00000fffffffffffffffffeffbbfbfffff3ffffffffffffffffffffff27fafffff3fff0ff0000fffff3ff0000000030f30000fffffffffffffffff0ff0030fffff3ff00c00000f3f330f00000000000c0000000030000f0c330f30030000030f300c00000000000000000000000000000000000000000f0f33003000000000000000000030000ffff00ff0000000000f00000ffffffffffffffff30ff0000ffff00ff0000000000000000000000000000000000c30000ffff30c30000000000000000b3ff03f7fffff7ff00f700b3fbff70f7ffffffffffffffffffff00fefffff7fff6ff0cf3b3fffbfb00fb03f2ffff00f3b7fb9bfeffffffffbbff00fefefbe2f3ffffffffffffffffffff3ffbfffffffffffffffffffffffffffffffffffff7ffffff00b3ffffffffe0ff00f3b7ff80ffffffffffffffffffffff00ffffffffffffff35b3fffff3ff0000000030ff0000ffffb2fffffffeffbaff00befffff7ff0000000030ff00000000000030ff0000f0fb0000ffffffff0000000030fb0000f3ffc4f7ffffffffe2f7e6ffbefb00b2fffffffffffffffff3ff00fbfffff3fff3ff0fbeb6fbf2ff00000000f2ff30b3ffff00fbfffff3fff3ff03faf7fbf7ffffffb3fbfffff3fffffffffffffffffffffffffffffffffff3fffff3fffff7ffffff03fffffffbff31f23ff7faff30f2fffffff7ffffffffffff60fff3fffffffffffffffffffffffffffff7ffffffffffffffffffffffffffff3fffffffffffffff12f3fffffbff40fe00fbb3ff40fffffffffffffffffff3ff0afffffff3fff7ff00f3ffffffff0000000030ff0000fffffffffffffffff3ff36ffffffffff0000000030fb00000000000030ff0000b0fb0000fffff7ff0000000030ff0000fffffffffffffffff7fffff3fffffffffffffffffffffffffffffffbfffffffff3ff00ffffffffff00000000ffff0fffffffffffffffffffffff00f3fffff3ffbbff00f0fffff7ff0000000030fb0000fffffffffffffffff3ff2eb2ffffffff0000000000000000000000000000000000330000fffff3ff0000000000f00000ffffffffffffffffffff72f7fffffffffffffffffffffffff7fff6f6fffff3ffffff20f7fffff7ff00000000ffffd0befffffffffffffffff2ff00f2fffffbff0000000000000000000000000000000000f30000f0f0300300000000003000000000000000000000000000000000000000f30000f3f030c00000000000f0000000f30000fffff0ff0000000000f00000fffffffffffffffffbff0000fffff3ff0000000000000000000000000000000000f30000ffff30ff0000000000f00000f2ff0af6fffff3ff00ffc0f6f3ff00fffffffffffffffffff3ff00f3fffff7fff7ff00faffffffff00ff00f3b2ff40f7f3ff0ff6fffff3fff7bf36b3f6ffcbbefffffffffffffffffbfffffffffffffffffffffffffffffff3ffb7fffffffffff3fffdf3ffffffff00fa01fff3ff00b3fffffffffffffffff3ff10f3fffff3fff2ff00fffffff3ff0000000030ff0000fffffffffffffffffbff8ff7fffff3ff00000000000000000000000000000000f0ff0000fffffeff0000000000f00000ffff77f6ffffffffffffefb6fffffbf3fffffffffffffffffbff33bffffff6fffbffc0b3fffff2ff00000000b3ff00b3fffff3fffffff6ffffff00f3fffff3ff00f00000ffff00ff0000000000f00000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000f30000ffff30ff0000000000c00000fffffffffffffffff0ff0000fffff3fffffffffffffffffff0ff0000fffff3fff0ff0030fffff3ff0000000000f30000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000300000f00000000000c0000000000000ffff00ff0000000000000000ffffffffffffffff00ff0030ffff00ff0000000000000000000000000000000000300000ffff00c0000000000000000000300000ffff00ff0030000030f00030fffffffffffffffff0ff0000fffff3ff00c00000000300300000000000f3000000f30000ffff30ff3033003030f00030fffffffffffffffff0ff0030fffff3fffffffffffffffffff0ff0030fffff3fff0ff0030fffff3ff0030003000f00030fffffffffffffffff0ff0000fffff3ff30030000ffff00ff0000000030f00000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000f30000ffff30ff0000000000f30000f0ff0000fffff3fff0ff0030f0ff0000fffffffffffffffff0ff0000fffff3fff0ff0030fffff3ff0000000030300000fffffffffffffffff0ff0030fffff3ff00c00000f00000000000000000c0000000c00000000000f000000000000000000000000000000000000000000000000000f0000000f000300000000000f0000000000000cfff00c00000000000f0000030f300f0f33f003000f0000003ff30c300000000000000f00000000000000000000000003fcf00000030000000c000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000c000000000000000c0000000300000ffff00f00000000000000000ffff00f3ff0300c030f30000ffff00030000000000000000000000000000000000f00000f0cc00000000000000f0000000f00000ffff00ff0000000000000000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000300000ffff00000000000000f00000fffffffffffffffff0ff0030fffff3fffffffffffffffffff0ff0030fffff3fff0ff0030fffff3ff0000000000f00000fffffffffffffffff0ff0000fffff3ff00000000f0000000000000000030000000000000c030000000c00000000000000000000000000000000000000000000000000000c0c00000000000000000000000f00000ffff30ff0000000000000000ffffffffffffffff00ff0000ffff00ff0000000000000000000000000000000000000000ffff00300000000000c0000030c00030ffff00ff0000000030f00000fffffffffffffffff0ff0030fffff3ff0000000030c300000000000030c0000030330000ffff00ff0000000000f30000fffffffffffffffffbff3fffffffffffffffffffffffffffffff3ffffffff3ffffff0030fffff7ff0000000030330000fffffffffffffffffbff00f7ffffffff00f3003000c000030000000030f0000000030000c3f300f00033000000c030030000000000f000000000000000f0000000c00000f3f300f30000000000f0000030f30000ffff30ff0000000000f00000ffffffffffffffff30ff0000ffff30ff30c3000030c300f30000000030f3000000030000ffff00ff0000000030000000ffff3ffffffff3ffffff3ff3fffffffffffffffffffffffffbfff3fbfffffbffffff00f2ffffffffbaf33cf3fbfff4f6fffffff3fffffffff7ffb0fffffff7fffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffff7ffffff00f7ffffffff00f302f7beff08feffffffffffffffffffff0bfffffffbfff0ff0030ffffffff0000000000ff0000fffffffffffffffffbff00ffffffffff0000000030f300000000000030f0000030f00000fffff0ff0000000000030000ffffbff7fffffbffffff7bffffffffffffffffffffffffffffffb7ffffffffffffff0030ffffffff00000000f0ff0000ffffffffffffffffffff00f3fffff7ff30300030ffff30ff0000000030f30000ffff30ffffff00ff30ff0000ffff30ff0000000000000000000000000000000000300000ffff00ff000000000030000000f00000ffff30ff00f0000000f00030ffff30ffffff30ff30ff0030ffff00ff00f00000ffff00ff0000000000f0000030ff3030ffff30ff00ff0030ffff30ff0000000000000000000000000000000000c000000000000000000000003000000000000000000000000000000000000000c00000000000c00000000000c0000000c00000ffff00ff0000000000f00000ffff30ffffff30ff30ff0030ffff00ff0000000000000000000000000000000000c00000ffff00ff0000000000f0000000c00030ffff00ff0000000030330000fffffffffffffffff0ff0000fffff3ff00f0000000f030f00000000030f0000000000000ffff00ff0030000030c30000fffffffffffffffff3fffffffffffffffffffffffffffffffffffff7fffff7fff0ff0030fffff3ff0000000000f00000fffffffffffffffff0ff0000fffff3ff00f00000ffff30ff0000000000c0000030003030ffff30ff00f00000303330030000000000000000000000000000000030c00000ffff30ff0000000030c0000000300030ffff30ff0000003000030030ffffffffffffffff00ff0030ffff00ff00f00030303030300000000000f0000030f00030ffff30ff00f300303030300030ff0000fffff2ff0000000000fb0000fffffffffffffffff7ff0030fffff3ff0000000000000000000000000000000000fb0000fffff0ff0000000000f00000fffffffffffffffff3ff3bfffffff7fffffffffffffffffffbff23befffff3fff2ff0030fffffbff0000000000ff0000fffffffffffffffffbff00b2fffff3ff0000000000000000000000000000000000f30000f3f330f30000000000f000000000000000000000000000000000000000f30000f3f330f30000000000f0000000f30000fffff0ff0000000000f00000fffffffffffffffff2ff0000fffff2ff0000000000000000000000000000000000f30000ffff30f30000000000f00000fbffb2fffffffbffbfbb23f6f7ffb2b2fffffffffffffffff3ff3ebefffffffff3ff00f0fffffbff00f000f0f0ff00b0fbff3ef3fffffffff3ff00f3fbfff3fffffffffffffffffffffff3b2fffffffffffffffffffffffff3ff27f3fffffbfff2ff00f0fffffbff00b000b0b0ff00f0fffffffffffffffffaff00bffffff3fff3ff00b0fffff3ff0000000000ff0000fffffffffffffffff2ff00f3fffffbff0000000000000000000000000000000000fb0000fffff3ff0000000000f30000f3ff2fbefffffbfffeff36f2feffb2f3fffffffffffffffff2ff3bf2fffff3fff3ff00b0fffff3ff00000000f0ff00b0fffffffffffffffff3ff00bbffffffff00f30000f3f330f30000000000f0000030f33033f3f330f330f3000030f330f30000000000000000000000000000000000f30000f3f330f30000000000f0000000f30000ffffb0ff0000000000f00000ffffb0ffffffb0ff30ff0000ffffb0ff00f30000f3f330f30000000000f0000000f30000ffff30f300f0000000f000000000000000000000000000000000000000f30000f3f330f30000000000f000000000000000000000000000000000000000f30000f3f330f30000000000f0000000f30000ffffb0ff0000000000f00000ffffb0ffffffb0ff30ff0000ffffb0ff0000000000000000000000000000000000f30000ffff30f30000000000f0000000f30000ffffb0ff0000000000f00000fffffffffffffffff2ff0000ffffffff0000000000000000000000000000000000f30000ffff30f30000000000f00000fffffffffffffffff3ff3ab3fffff7fffffffffffffffffff3fffeb2fffff3fff6ff0030fffff3ff0000000000fb0000fffffffffffffffff2ff00b0fffffbff00f30000f3f330f30000000000f0000000f30000f3f330f300f3000030f330f30000000000000000000000000000000000f30000f3f330f30000000000f0000000f30000ffffb0ff0000000000f00000ffffffffffffffff30ff0000ffffb0ff0000000000000000000000000000000000f30000ffff30f30000000000f00000f3ff00f0fffff3ff00b000f0f0ff00f0fffffffffffffffffaff00bffffffbfff0ff00b0b0fbf0f000b000b0f0ff00f0b0fb00f0fffff6ffb0fb00f0f0ff00b0fffffffffffffffff7fff3ffffffffffffffffffffffffffffffbffbfffff7ffffff00f0ffffffff00b000b0b0ff00f0ffffffffffffffffffff00fffffffffffbff00b0fffffaff0000000030ff0020b2ffb3b6fffff2fff3ff00fbfffff6ff0000000030fb00200000000030fb0020b0fb0020fffff2ff0000000030ff0020f7ff00b0fffff3ff00b000f0f0ff00b0fffffffffffffffff7ff00fafffff2ffb3ff00f0b3fff3ff00000000b0fb00b0f2ff00b6fffff3ffbbff00f2f2fff3f2fffff3fffffffbffffff73fffffffbfffffffffffffffffff7fffffffffff3ffffff00f0ffffffff00b000b0b0ff00f0fffff7fffffff7fff7ff00fff3fffffffffffffffffffffffffffff3fffffbfffffffffffffffffffffff3fbfffff3ffffff00b0ffffffff00f000f0f0ff00f0fffffffffffffffff7ff00fffffffffffeff00b0ffffffff0000000030ff0020fffffffffffffffff3ff00ffffffffff0000000030ff00200000000030ff0020f0ff0020fffff3ff0000000030fb0020fffffff3fffffffffffff7f3fffffffffffffffffffffffffffffbf3fffffffff7ff00b0ffffffff00000000f0ff00f0ffffffffffffffffffff00fffffffffff2ff00f0fffff3ff0000000030fb0020fffffffffffffffff6ff00f2fffff3ff0000000000000000000000000000000000fb0000fffffaff0000000000f00000fffffffffffffffffafff6b3fffff3fffffffffffffffffff7ff2ef2fffff7fffeff00b0fffff3ff00000000b0ff00b0fffffffffffffffff2ff00b2ffffffff0000000000000000000000000000000000f30000f3f330f30000000000f000000000000000000000000000000000000000f30000f3f330f30000000000f0000000fb0000fffff0ff0000000000f00000fffffffffffffffffeff0030fffff2ff0000000000000000000000000000000000fb0000ffff30ff0000000000f00000f2ff00b0fffffeff00f000f0f0ff00b0fffffffffffffffffeff00b3fffffbfff2ff00f0fffff2ff00b000f0f0ff00f0f3ff00b0fffffbfff0ff00f0b0ff00f0fffffffffffffffffffffffffffffffffffffffffffffffff7fffff3fffffffff3ff00f0fffff3ff00f000b0f0ff00b0fffffffffffffffff3ff00f2fffff7fff2ff00f0fffff6ff0000000030ff0020fffffffffffffffff2ff00f2fffff3ff00000000000000000000000000000000b0fb0020fffff3ff0000000030fb0020faff36f2fffff2fffeff6ff7f3ffbaf3fffffffffffffffff7ff32b2fffff2fff3ff00b0fffffeff00000000b0ff00b0f2fff7fffffffafff3ff00bffffffaff30fb0000ffffb0ff0000000000fb0000ffffb0ffffffb0ffb0ff0030ffffb0ff0000000000000000000000000000000000fb0000ffffb0fb0000000000f00000b0ff0030ffffb0ffb0ff0030b0ffb0ffffffb0ffffffb0ffb0ff0030ffffb0ffb0ff0030ffffb0ff0000000000fb0000b0ffb0b0ffffb0ffb0ff0030ffffb0ff000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000300000000000c0000000000000ffffb0ff0000000000000000ffffb0ffffffb0ffb0ff0000ffffb0ff0000000000000000000000000000000000000000ffff0000000000000000000030fb0000ffffb0ff0000000000fb0000fffffffffffffffff0ff0030fffff3ff30fb000030fb30fb0000000000fb000030fb0000ffffb0fb0000000000fb0000fffffffffffffffff0ff0030fffff3fffffffffffffffffff0ff0030fffff3ffb0ff0030fffff3ff0000000000fb0000fffffffffffffffff0ff0030fffff3ff30fb0000ffffb0ff0000000000fb0000ffffb0ffffffb0ffb0ff0030ffffb0ff0000000000000000000000000000000000fb0000ffffb0fb0000000000f30000b0fb0030ffffb0ffb0fb0030b0fb0030ffffffffffffffffb0ff0030ffffb0ffb0fb0030ffffb0fb0000000000fb0000b0fbb0b0ffffb0fbb0fb0030bbfbb0fb00c0000000f00000000000000030000000c00000f000000000c00000000000000000000000000000000000000000000000000000000000000000000000c0000000000000ffffb0ff0000000000300000ffffb0ffffffb0ff30ff0000ffffb0ff00000000000000000000000000c0000000c00000ffff000000f00000000000000000000000000000000000000000000000000000000000f00000000000300000000000000000000000000000000000000000000000c000000000000000f0000000000000ffffb0ff0000000000000000ffffb0ffffffb0ff30ff0000ffffb0ff0000000000000000000000000000000000f00000ffff0000000000000000000000f30000ffffb0ff0000000000c00000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000c00000ffff00300000000000c00000fffffffffffffffff0ff0030fffff3fffffffffffffffffff0ff0030fffff3ffb0ff0030fffff3ff0000000000fb0000fffffffffffffffff0ff0030fffff3ff00000000000000f0000000000000000000c0000000f0003000c0000000000000000000000000000000000000000000000000000000000030000000000000000000f00000ffffb0ff0000000000000000ffffffffffffffff30ff0000ffffb0ff0000000000000000000000000000000000000000ffff0030000000000000000030fb0000ffffb0ff0000000000fb0000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000fb0000ffffb0fb0000000000f00000fffffffffffffffffbfffbffffffffffffffffffffffffffffff3ffbfffff3fffbff0030fffff3ff0000000000fb0000ffffffffffffffffffff00ffffffffff0000000000000000000000000000000000f30000f3f330f30000000000f000000000000000000000000000000000000000f30000f3f330f30000000000f0000000f30000ffffb0ff0000000000f00000ffffffffffffffffb0ff0000ffffb0ff0000000000000000000000000000000000f30000ffff30f30000000000f00000ffff3ffffffff7fff7ff7ff3fffff3fffffffffffffffffff7ffb3fffffffbffffff00b0fffff7ff00b000f0f0ff00f0fffffffffffff3ffffff00fff3fffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffbfbfffff7fff3ff00f0ffffffff00f000f0b0ff00f0fffffffffffffffffbff00f7fffff3fff6ff0030ffffffff0000000000ff0000ffffffffffffffffffff00fffffffbff0000000000000000000000000000000000fb0000fffff0ff0000000000f30000f7fffffbfffffffff7fff3ffffffffffffffffffffffffffffff3fffffffffffffff0030ffffffff00000000b0ff0000ffffffffffffffffffff00ffffffffff00f30000ffffb0ff0000000000f30000ffffb0ffffffb0ffb0ff0000ffffb0ff0000000000000000000000000000000000f30000ffff30f30000000000f0000000f30000ffffb0ff0000000000f30000ffffb0ffffffb0ffb0ff0000ffffb0ff00f30000ffffb0ff0000000000f30000b0ffb0b0ffffb0ffb0ff0000ffffb0ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00000000000f0000000000000000000f30000ffffb0ff0000000000f00000ffffb0ffffffb0ffb0ff0000ffffb0ff0000000000000000000000000000000000f30000ffff30f30000000000f0000000f30000ffffb0ff0000000000f30000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000f30000ffff30f30000000000f30000fffffffffffffffff7fffffffffffbfffffffffffffffffffbff3fffffffffffb0ff0030fffff3ff0000000000fb0000fffffffffffffffff0ff00b0fffff3ff00f30000f3f330f30000000000f3000000f30000f3f330f300f3000030f330f30000000000000000000000000000000000f30000f3f330f30000000000f3000000f30000ffffb0ff0000000000f30000ffffffffffffffffb0ff0000ffffb0ff00f3000000f300000000000000f3000000f30000ffff30f30000000000f30000b0ff0030ffffffff0000000030fb0020fffffffffffffffff2ff0030fffff3ff0000000030ff00200000000030fb002030ff0020fffff0ff0000000030ff0020fffffffffffffffff3ff3ebffffff7fffffffffffffffffff7ff3bb3fffffffff7ff0030fffff7ff0000000030ff0030fffffffffffffffff7ff00b6ffffffff30fb0020bbffb0ff0000000030fb002030ff0020fbfbf0fb30ff002030fb20200000000030ff00200000000030fb002030fb0020fffbf0fb0000000030ff002030ff0020fffff0ff0000000030ff0020fffffffffffffffffaff0030ffffffff30ff002030fb30bb0000000030ff002030ff0020ffffb0fb0000000030fb0020fbffa7f3ffffffffbbbfaef2fffffefbfffffffffffffffffbff73fffffffffff7ff00b3fffffbff00b300b2f3ffc0f3f3ff37f6fffff3ffffffc0fff3fffffffffffffffffffffff7fff7f3fffff3fffffffffffffffffffbff3fbffffffbffffffd0fbffffffffa0b35bfef2ff00b6ffffffffffffffffffff08fffffffbffffff1ff3ffffffff0000000030ff0020fffffffffffffffff7ffc5b2fffff3ff0000000030fb00200000000030ff002030ff0020fffff3ff0000000030fb0020feff3afbffffffffffff73b2f3fff3f3fffffffffffffffff3ff73fafffffffff3ffd0f3fffffbff00000000f3ff40bffffffffffffffffffaff96fefffffbfff0fb0030fffbfbfb0000000030ff0020f2fbb7bbffffb7fbb2fb0030ffffb3fb0000000000000000000000000000000000ff0000fbfbf0ff0000000000f00000f0ff0030fffffffff0bb0030b0fb0030fffffafffffff3fff2ff0030fffffaffb0ff0030fbffb6fb0000000030ff0030f3ffffb2fffff7ffbafb0030bffffbfb0000000000000000000000000000000000fb0000fffbf0ff0000000000f000000000000000000000000000000000000000ff0000fbffb0ff0000000000f0000030fb0000ffffb0ff0000000000f00000fffffefffffff2ffb3ff0030ffffb3ff0000000000000000000000000000000000ff0000ffffb0fb0000000000f00000f0fb0030ffffb3ff0000000030fb0020fffffffffffffffff2ff0030fffff3ff0000000030ff00200000000030ff002030fb0020ffffb0ff0000000030fb0020fffffffffffffffff6ffe3fbfffff3ffffffffffffffffffffff36fefffff7ffffff0030fffff3ff0000000030fb0030fffffffffffffffffeff00f0fffffbff30ff0030fbfbb0ff0000000030fb002030ff0030fbfbb0ff30ff0030beffb0fb0000000000000000000000000000000030fb0020fbffb0fb0000000030fb002030ff0030ffffb0ff0000000030ff0030fffffffffffffffffbff0030fffffaff30ff003030ff30fb0000000030ff003030ff0030fffff0ff3030003030fb0030f6ff03f3fffffbff20f300fff2ff20f6ffffffffffffffffffff00fefffff7ffb2fb0cb2b3ffffff00f300b7befb03fbbefb0bf3fffffefffaffc0bbbfff02bbffffffffffffffffffff3ffffffffffffffffffffffffffffffffff3fffff7ffffff00b2ffffffffc0ffdef3f3ff00f3ffffffffffffffffffff00ffffffffffffff3cb3fffff3ff0000000030ff0020fefff2bffffffefff3ff00b3fffff7ff0000000030ff00200000000030ff0020f0ff0020fffff2ff0000000030fb0020f3ffc0f3fffffeff03b70afbbefb0cf2fffffffffffffffff3ff00bffffff3fff7ff0ffbb6fbf3ff00000000f3ff18fafffb00fffffffbfff3ff0dfef3fff3f3ffffb3fbfffffbffffff37f7fffffbfffffffffffffffffff3fffff3fffffbffffff83ffffffffff1ff307f7ffff00b3fbffffffffffffffffff90fffffffffffffffffffffffffffffffff3fffffffffffffffffffffffffffff7fbffffffffffff30faffffffff00f600ffb3fff0fffffffffffffffffff3ff00fffffff7fff7ff01f7fffff7ff0000000030ff0020fffffffffffffffff3ffd0fffffff7ff0000000030fb00200000000030ff0020f0fb0020ffffffff0000000030ff0020fffffffffffffffff3fff7f3ffffffffffffffffffffffffffffffffffffffffffff00ffffffffff00000000f3ff37b3ffffffffffffffffffff00f3ffffffffffff00f0fffff7ff0000000030fb0020fffffffffffffffff3ff0ff3fffff7ff0000000000000000000000000000000000fb0000fffffbff0000000000f00000fffffffffffffffffffff2fafffffffffffffffffffffffff2fff3f6fffff7ffffff00f7ffffffff00000000ffff50f3ffffffffffffffffffff03f2fffffbff0000000000000000000000000000000000ff0000ffffb0fb0000000000f000000000000000000000000000000000000000fb0000fffbb0ff0000000000f0000030ff0000fffff0ff0000000000f00000fffffffffffffffffeff0030fffff3ff0000000000000000000000000000000000fb0000ffffb0ff0000000000f00000ffff0bf2fffff3ff2cbe38b7f3ff00f7fffffffffffffffffaff0efbfffff3fff3ff00f2fffffeff1bff00f7f3ff00fff3ff0ffbfffffffff3bf3cb2f2ff03ffffffffffffffffffffffffffffffffffffffffffffffffffffffb7f7fffffffffefffef6ffffffffc0ffe0fff3ff00fffffffffffffffffff3ff14f3fffff3fff3ff00f3fffff3ff0000000030ff0020fffffffffffffffff3ff0bfffffff3ff00000000000000000000000000000000f0ff0020fffff3ff0000000030fb0020ffff7ff3ffffffffffffbff6f3ffffb3fffffffffffffffffaffa2fbfffff7fffeffc5fffffffaff00000000b2ff00f3f3fffffffffff3ffffff00fbfffff3ffb0fb0030fffff6ff0000000030ff0000fffffffffffffffffeff0030fffff3ff0000000000000000000000000000000000fb0000ffffb0ff0000000000f00000fffffffffffffffff3ff23bbfffff3fffffffffffffffffff2ffefb2fffff3fff7ff0030fffff3ff0000000030fb0030fffffffffffffffff3ff00b3fffffbff0000000000000000000000000000000000000000f030000000000000000000000000000000000000000000000000000000000000300000000000000000f0000000300000ffffb0ff0000000000c00000fffffffffffffffff3ff0030ffffb3ff0000000000000000000000000000000000000000ffff00000000000000000000bbfb3bb3fffff3ffb3fa23f6f2ffb3b3fffffffffffffffff3fff7b2fffff3ffb2ff00f0bfffb2ff00b000b0f0fb00f0befb32bbffffb2fff3bb00b3b6fbb3f2ffffffffffffffffffff32b7fffff3fffffffffffffffffffaff2ef3fffff7fff3ff00b0fffff7ff00f000f0f0fb00f0fffffffffffffffffbff00f2fffffffffeff00f0fffffeff0000000030fb0020fffffffffffffffff7ff00f6fffff7ff0000000000000000000000000000000030ff0020ffffb2ff0000000030fb0020f7ff22b3fffff7fffeff36b2fbffb2f7ffffffffffffffffffff32befffffffffeff00f0fffff3ff00000000b0ff00f0fffffffffffffffff6ff00b6ffffffff00c0000000f000000000000000c0000000c00000000000c00000000000f000000000000000000000000000000000000000c0000030f000000000000000f0000000000000ffffb0ff0000000000f00000ffffb0ffffffb0ff30ff0000ffffb0ff00000000000000000000000000f0000000000000ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030c000000000000000c0000000300000ffffb0ff0000000000000000ffffb0ffffffb0ff30ff0000ffffb0ff0000000000000000000000000000000000000000ffff00c00000000000c0000000f30000ffffb0ff0000000000000000fffffffffffffffffaff0000fffff3ff0000000000000000000000000000000000000000ffff00000000000000300000fffffffffffffffff2ff33befffffbfffffffffffffffffff2ff23b7fffff3fff2ff0030fffff3ff0000000000ff0000fffffffffffffffff2ff00b0fffff3ff00c00000f00000f0000000000000000000c00000f0f0000000c00000000000000000000000000000000000000000000000000000f0000000000000000000000000c00000ffffb0ff0000000000000000ffffffffffffffff30ff0000fffff3ff0000000000000000000000000000000000000000ffff00300000000000000000f3ff00f0fffff3ff0000000030fb0020fffffffffffffffff2ff00b0fffff7ff0000000030ff00200000000030ff002030fb0020fffff2ff0000000030ff0020ffffffffffffffffffff3fffffffffffffffffffffffffffffffbff3fffff7ffffff00f0ffffffff00000000f0fb00f0fffffffffffffffffbff00f7fffffffffbff00f0fbffb3fb0000000030ff0020f7fffefbfffff2fff2ff00b0bafbb3fb0000000030fb00200000000030fb002030fb0020fbfbf3fb0000000030ff0020beff00f0ffffb3ff0000000030fb0020fffffffffffffffff2ff00b0fffff2ff30ff002030fb30ff0000000030ff002030fb0020ffffbbff0000000030fb0020f7ff3ffffffff7fff7fffff3fffffffffffffffffffffffff3fff3fbfffff3ffffff40f7fffff3ffb2f328fbf3ffe0b6fffffff3ffffffffffff84fffbfff7fffffffffffffffffffffffffbfffffffffffffffffffffffffffff7fffffff7fffbff00f3ffffffff00f20ef7b2ff00fefffffffffffffffff3ff35fffffff3fff3ff00f0ffffffff0000000030ff0020fffffffffffffffffbff00fffffff3ff0000000030fb00200000000030fb002030fb0020fffff3ff0000000030ff0020ffff3ffffffffbffffff7bfff7ffffffffffffffffffffffffff77fffffffffff3ff00b0ffffffff00000000f0ff00f0ffffffffffffffffffff00fbfffff7ffb7fb00f0ffffb3ff0000000030fb0020ffffb6ffffffb7ffbaff00f0fffff2ff0000000000000000000000000000000000fb0000ffffbaff0000000000f00000f2fbf7feffffb3fffeff62f3fafff7befffff3fffffff3fff7ff22f2fffff3ffb2ff00b0fffff3ff00000000b0ff00b0b6ffb6f2ffffb2fffeff00f0ffffbfff0000000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000030fb0000fffff0ff0000000000f00000ffffb2ffffffb3ffb3ff0030fffffeff0000000000000000000000000000000000fb0000ffff30ff0000000000f00000bbfb00b0ffffb2ff00b000f0b0ff00b0fffffffffffffffffbff00f0fffffbfff3ff00b0f3fff3fb00b000b0b0fb00f0f3ff00f0fffff3ffb0bb00b0f0fb00b0fffffffffffffffff7fffffffffffbfffffffffffffffffff7fffff7fffff7fff7ff00f0fffff3ff00b000b0b0fb00f0fffffffffffffffff7ff00f0fffff3fff7fb00f0ffffbaff0000000030ff0020f3fff3b3ffffb3ffffff00f0fbffb6ff0000000000000000000000000000000030fb0020fffff3ff0000000030ff0020f3ff00b0fffff7ffbfbb00b0f3ffbabeffffffffffffffffb7ff00b0ffffb7fffbfb00b0fffbfefb00000000f0fb00f0f3fbbbbbfffff3ffb3fb00b0f2fbbbbfb0ff0000fffff0ff0000000000fb0000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000fb0000fffff0ff0000000000f00000fffffffffffffffff2ff22b2fffff3fffffffffffffffffff2ff22b2fffff3fff2ff0030fffff3ff0000000000ff0000fffffffffffffffff2ff00b2fffff3ff0000000000000000000000000000000000f30000f0c300f00000000000f000000000000000000000000000000000000000c00000f03030f3000000000000000000000000fffff0ff0000000000300000fffffffffffffffff0ff0000fffff2ff0000000000000000000000000000000000000000ffff30030000000000c00000f2ff22b2fffff3ffb2ba22b2b2ffb2b2fffffffffffffffff2ff22b2fffff3fff2ff0030fffff3ff00300030b0ff0030f2ff22b2fffff3fff2ff00b2f3fff3fffffffffffffffffff2ff22b2fffff3fffffffffffffffffff2ff22b2fffff3fff2ff0030fffff3ff00300030b0ff0030fffffffffffffffff2ff00b2fffff3fff2ff0030fffff3ff0000000000ff0000fffffffffffffffff2ff00b2fffff3ff0000000000000000000000000000000000fb0000fffff0ff0000000000f30000f2ff22b2fffff3fff2ff22b2f2ffb2b2fffffffffffffffff2ff22b2fffff3fff2ff0030fffff3ff00000000b0ff0030fffffffffffffffff2ff00b2fffff3ff00000000030000f00000000000f0000030003000000000f30000000000f300f30000000000000000000000000000000000000000c03000c000000000000000000000000030ff30300000000000300000ffff00f0ffff30f000f0000033f000f000000000f0f300c3000000000000000000030000ffff000000f00000000000000000000000000000000000000000000000f3000000c030f30000000000f000000000000000000000000000000000000000f0000030c030000000000000f00000000000000f0f00f00000000000000000ffff00f0c0ff000330f30000ffff30f00000000000000000000000000000000000000000ffff00030000000000c0000000f00000fcff00f00000000000c00000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000300000ffff00030000000000000000fffffffffffffffff2ff22b2fffff3fffffffffffffffffff2ff22b2fffff3fff0ff0030fffff3ff0000000000fb0000fffffffffffffffff0ff00b0fffff3ff00c00000030030c000000000000000000030000030f000f000f30000000000f00000000000000000000000000000000000f00000c0300033000000000000000000f000000cff00f00000000000f00000ffffffffffffffff00c00000ffff300000000000000000000000000000000000000000000c0f30030000000000f00000b0ff0030fffff0ff0030003030fb0030fffffffffffffffff0ff0030fffff3ff30fb003030fb30300030003030fb003030fb0030fffff0ff3033003030fb0030fffffffffffffffffffff3fffffffffffffffffffffffffffffffffbfffff7ffffff0030ffffffff0030003030ff0030ffffffffffffffffffff00ffffffffffb0ff0030fffff0ff0000000030fb0000b0ffb0b0fffff0ffb0ff0030fffff0ff0000000030fb00000000000030fb000030fb0000fffff0ff0000000030fb0000b0ff0030fffff0ff0030003030fb0030fffffffffffffffff0ff0030fffff2ff30fb003030fb30fb0000000030fb003030fb0030fffff0ff3033003030fb0030f7fff3fffffffbfff7ff3ffff7fffffffffffffffffffffffffffffffffff7ffffff0030fffffbff00300030b0ff0030fffffffffffff7fff7ff00fff3fffffffffffffffffffffffffffff3fffffbfffffffffffffffffffffff7fffffff3ffffff0030ffffffff00300030b0ff0030fffffffffffffffff3ff00fffffffffff2ff0030fffff7ff0000000030ff0000fffffffffffffffff7ff00fbfffff7ff0000000030fb00000000000030fb000030fb0000fffff0ff0000000030fb0000fffffff3fffffffff7fff3fbf7fffffffffffffffffffffffffffffbfffffffff3ff0030ffffffff00000000b0ff0030ffffffffffffffffffff00fbffffffffb0ff0030fffff0ff0000000030fb0000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000fb0000fffff0ff0000000000f00000fffffffffffffffff2ff22b2fffff3fffffffffffffffffff2ff22b2fffff3fff2ff0030fffff3ff0000000030ff0030fffffffffffffffff2ff00b2fffff3ff0000000000000000000000000000000000030000303000300000000000f000000000000000000000000000000000000000000000f3c000330000000000f0000000fb0000fffff0ff0000000000f00000fffffffffffffffff0ff0030fffff2ff0000000000000000000000000000000000fb0000ffff30ff0000000000f00000f2ff0030fffff2ff0030003030ff0030fffffffffffffffff2ff00b2fffff3fff2ff0030fffff2ff0030003030ff0030f2ff0030fffff2ff3033003030ff0030fffffffffffffffffffffffffffffffffffffffffffffffff3fffff3fffffffff2ff0030fffff3ff0030003030ff0030fffffffffffffffff2ff00b2fffff3fff2ff0030fffff2ff0000000030ff0000fffffffffffffffff2ff00b2fffff2ff0000000000000000000000000000000030fb0000fffff0ff0000000030f30000f2ff22b2fffff2fff2ff22b2f2ffb2b2fffffffffffffffff2ff22b2fffff2fff2ff0030fffff2ff0000000030ff0030f2fff2fffffff2fff2ff00b2fffff2ff30f00000fff000c00000000000c00000ffff00c0ffff30f000300000c0ff00c00000000000000000000000000000000000000000ffff00030000000000c0000000c30000ff0f00f030f0000000300030ffff0030fff000f300000000ffff00f030c000303c300003000000000000000030300000ffff00030003003003f300f00000000000000000000000000000000000000000f000003000000000000000000000000000000000000000000000000000000000000000000000000000c0000000000000ffff30f0000000000000000003ff0000ffff00f030c000003fff00000000000000000000000000000000000000000000ffff0000000000000000000000000000f0cc30f00000000000f00000fffffffffffffffff0ff0000fffff3ff0000000030f30000000000000003000030330000ffff30030000000000c00000fffffffffffffffff0ff0000fffff3fffffffffffffffffff0ff0000fffff3ff00ff0030fffff3ff0000000000000000fffffffffffffffff0ff0030fffff3ff00f000000fcf00c0000000000000000003f300c003c3000030030030ffff30f30000000000000000000000000000000000f00000ffff00300000000000f0000000f00000ff00300330c3003000f30000ffffffffffffffff00f30000f0ff30f000000000ffff00300000000000f0000000f00000fff0003300c0003000c000000000000030f000300000000000f00000000000000000000000000000000000000000000000000000000000000000000000f00000000000f00000000000c0000000000000fff000000000000000300000f0fc00f3f00000c000330000f0ff00f300000000000000c0000000000000000000000000c3ff000000f00000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000fcf300f00000000000300000cfff0003ffff003030f00000cfff00000000000000000000000000000000000000f00000ff3300000000000000f0000000c00000ffff00f00000000000000000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000f00000f0c300000000000000000000fffffffffffffffff0ff0030fffff3fffffffffffffffffff0ff0000fffff3ff30ff0030fffff3ff0000000000c00000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000c00000000000f00000000000000000000000000000000000000000000000000000000000000030000000000000000000f00000ffff00000000000000000000ffffffffffffffff00000000ff0000000000000000000000000000000000000000000000ffff00f00000000000f0000030300000ffff00ff0000000000c00000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000f00000f30330f30000000000000000ffffffffffffffffffff3bffffffffffffffffffffffffffffffbffffffff3fffbff0030fffff7ff0000000000f00000ffffffffffffffffffff00ffffffffff0000000000000000000000000000000000000000c0f300c000000000000000000000000000000000000000000000000000c0000000c300c30000000000f0000000000000f3ff00c00000000000c00000ffffffffffffffff000000000cff30030000000000000000000000000000000000f30000ffff00f30000000000300000f7fff3fffffff7fff7fffff7fffff3fffffffffffffffffff7ffb3fffffff3ffffff0030fffff3ff00300030b0ff0030fffffffffffff3ffffff00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb7fffffff7fffbff0030ffffffff00300030b0ff0030ffffffffffffffffffff00f7fffff7fff2ff0030ffffffff0000000000ff0000ffffffffffffffffffff00fffffffbff0000000000000000000000000000000000300000fffff0ff0000000000f00000f7ff3ff3fffffffff7ff33fff7ffffffffffffffffffffffffff3ffffffffffff7ff0030ffffffff00000000b0ff0000ffffffffffffffffffff00fbffffffff00f30000ff3300c30000000000f00000ffff00000fff00c300f00000ffff00000000000000000000000000000000000000f00000ffff00f00000000000c0000000c00000ffff00330000000000000000ffff0000ffff00f030f30000cfff00c000f00000ff0000c30000000000f0000000c03000f0c330f000c300000f30300300000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000f0000030c00000000000000000000000f00000000c00f00000000000000000ffff0033fffc000000f00000ffff30f00000000000000000000000000000000000f00000fcff00f00000000000f0000000f30000ffff00000000000000f00000fffffffffffffffff0ff0000fffff3ff00000000000000000000000000000000003000003f0000c00000000000f00000fffffffffffffffff3fffffffffffffffffffffffffffffffbffffffffffffff00ff0000fffff3ff0000000000030000fffffffffffffffff0ff00b0fffff3ff00000000c0c000c3000000000000000000000000030030c300000000003000f00000000000000000000000000000000000300000f0f030000000000000c30000003000000fff30f00000000000f30000ffffffffffffffff30f00000ffff30f00000000000f000000000000000c3000000000000ffff00f00000000000f0000030ff0030fffff0ff0000000030fb0000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000fb0000fffff0ff0000000000f00000fffffffffffffffff2ff36f3fffff3fffffffffffffffffff7ff3bb2ffffffffffff0030fffffbff0000000030ff0000ffffffffffffffffffff00befffff7ff0000000000000000000000000000000000fb0000fbfb30fb0000000000f000000000000000000000000000000000000000fb0000fbfb30fb0000000000f0000000fb0000fffff0ff0000000000f00000fffffffffffffffff0ff0030fffff2ff0000000000000000000000000000000000fb0000ffff30fb0000000000f00000ffffeff3fffff3ffbfbffff2fffff2f2ffffffffffffffffffff7bf7ffffffffffffb0bbfffffbff00f300b3f3ffa3f3ffff32f6fffffffffeff00fff3fffffffffffffffffffffff2fff7b2fffff3fffffffffffffffffff3ffb7bffffff3ffffffccf3ffffffff00f370feb2ff00b3ffffffffffffffffffff00fefffff7fff3ff10f3fffff7ff0000000030ff0000fffffffffffffffffbff00feffffffff0000000000000000000000000000000030fb0000fffff0ff0000000030f30000f7ffefb7fffffffffbffb3f3f2fffff3fffffffffffffffff3ff7bfafffffffff3ffd0f3fffff3ff00000000f7ff00bfffffffffffffffffffffdcbefffff3ff30fb0030fbfbb0fb0000000030fb0000b0fbb0bbfbfbb0fbb0fb0030bafbb0fb0000000000000000000000000000000000fb0000fbfbb0fb0000000000f0000030fb0030ffffb0ff3033003030fb0030ffffb0ffffffb0ffb0ff0030ffffb0ff30fb0030fbfbb0fb0000000030fb0000b0fbb0b0ffffb0fbb0fb0030bafbb0fb0000000000000000000000000000000000fb0000fbfb30fb0000000000f000000000000000000000000000000000000000fb0000fbfb30fb0000000000f0000000fb0000ffffb0ff0000000000f00000ffffb0ffffffb0ffb0ff0030ffffb0ff0000000000000000000000000000000000fb0000ffff30fb0000000000f0000030fb0030ffffb0ff0000000030fb0000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000fb0000ffffb0fb0000000000f00000fffffffffffffffffeffbbfbfffff3ffffffffffffffffffffff27fafffff3fff0ff0030fffff3ff0000000030fb0000fffffffffffffffff0ff00b0fffff3ff00fb0000fbfbb0fb0000000000f0000000fb0000fbfbb0fb00fb0000bafbb0fb0000000000000000000000000000000000fb0000fbfbb0fb0000000000f0000000fb0000ffffb0ff0000000000f00000ffffffffffffffffb0ff0030ffffb2ff0000000000000000000000000000000000fb0000ffffb0fb0000000000f00000b3ff03f7fffff7ff00f700b3fbff70f7ffffffffffffffffffff00fefffff7fff6ff0cf3b3fffbfb00fb03f2ffff00f3b7fb9bfeffffffffbbff00fefefbe2f3ffffffffffffffffffff3ffbfffffffffffffffffffffffffffffffffffff7ffffff00b3ffffffffe0ff00f3b7ff80ffffffffffffffffffffff00ffffffffffffff35b3fffff3ff0000000030ff0020ffffb2fffffffeffbaff00befffff7ff0000000030ff00200000000030ff0020f0fb0020ffffffff0000000030fb0020f3ffc4f7ffffffffe2f7e6ffbefb00b2fffffffffffffffff3ff00fbfffff3fff3ff0fbeb6fbf2ff00000000f2ff30b3ffff00fbfffff3fff3ff03faf7fbf7ffffffb3fbfffff3fffffffffffffffffffffffffffffffffff3fffff3fffff7ffffff03fffffffbff31f23ff7faff30f2fffffff7ffffffffffff60fff3fffffffffffffffffffffffffffff7ffffffffffffffffffffffffffff3fffffffffffffff12f3fffffbff40fe00fbb3ff40fffffffffffffffffff3ff0afffffff3fff7ff00f3ffffffff0000000030ff0020fffffffffffffffff3ff36ffffffffff0000000030fb00200000000030ff0020b0fb0020fffff7ff0000000030ff0020fffffffffffffffff7fffff3fffffffffffffffffffffffffffffffbfffffffff3ff00ffffffffff00000000ffff0fffffffffffffffffffffff00f3fffff3ffbbff00f0fffff7ff0000000030fb0000fffffffffffffffff3ff2eb2ffffffff0000000000000000000000000000000000fb0000fffff3ff0000000000f00000ffffffffffffffffffff72f7fffffffffffffffffffffffff7fff6f6fffff3ffffff20f7fffff7ff00000000ffffd0befffffffffffffffff2ff00f2fffffbff0000000000000000000000000000000000fb0000fbfb30fb0000000000f000000000000000000000000000000000000000fb0000fbfb30fb0000000000f0000000fb0000fffff0ff0000000000f00000fffffffffffffffffbff0030fffff3ff0000000000000000000000000000000000fb0000ffff30ff0000000000f00000f2ff0af6fffff3ff00ffc0f6f3ff00fffffffffffffffffff3ff00f3fffff7fff7ff00faffffffff00ff00f3b2ff40f7f3ff0ff6fffff3fff7bf36b3f6ffcbbefffffffffffffffffbfffffffffffffffffffffffffffffff3ffb7fffffffffff3fffdf3ffffffff00fa01fff3ff00b3fffffffffffffffff3ff10f3fffff3fff2ff00fffffff3ff0000000030ff0000fffffffffffffffffbff8ff7fffff3ff00000000000000000000000000000000f0ff0000fffffeff0000000030f30000ffff77f6ffffffffffffefb6fffffbf3fffffffffffffffffbff33bffffff6fffbffc0b3fffff2ff00000000b3ff00b3fffff3fffffff6ffffff00f3fffff3ffb0fb0030ffffb0ff0000000030fb0000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000fb0000ffffb0ff0000000000f00000fffffffffffffffff0ff00b0fffff3fffffffffffffffffff0ff00b0fffff3fff0ff0030fffff3ff0000000030fb0000fffffffffffffffff0ff00b0fffff3ff0000000000000000000000000000000000300000f000000000000000000000000000000000000000000000000000000000000000f00000000000000000f0000000000000ffffb0ff0000000000c00000ffffffffffffffffb0ff0030ffffb2ff0000000000000000000000000000000000300000ffff00c00000000000000000b0fb0030ffffb0ff3030003030fb0030fffffffffffffffff0ff0030fffff3ffb0fb0030bafbb0fb0030003030fb0030b0fb0030ffffb0ff3033003030fb0030fffffffffffffffff0ff00b0fffff3fffffffffffffffffff0ff00b0fffff3fff0ff0030fffff3ff0030003030fb0030fffffffffffffffff0ff00b0fffff3ffb0fb0030ffffb0ff0000000030fb0000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000030fb0000ffffb0ff0000000030f30000f0ff0030fffff3fff0ff0030f0ff0030fffffffffffffffff0ff0030fffff3fff0ff0030fffff3ff0000000030fb0000fffffffffffffffff0ff0030fffff3ff00000000f00000000000000000f0000000000000f00000f00000000000000000000000000000000000000000000000000030000000f00030000000000030000000000000ffff00f30000000000000000303300f0f00f00f00030000000cf00c300000000000000f0000000000000000000c0000030ff00000000000000c0000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000c0000000000000ffff00c00000000000000000ffff00f0fff300c030030000ff3f00030000000000000000000000000000000000000000ff300000000000000030000000f30000ffffb0ff0000000000000000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000300000ffff00000000000000000000fffffffffffffffff0ff00b0fffff3fffffffffffffffffff0ff00b0fffff3fff0ff0030fffff3ff0000000000fb0000fffffffffffffffff0ff00b0fffff3ff00000000300000c0000000000030000000000000c03000000000000000000000000000000000000000000000000000000000000030c00000000000000000000000000000ffffb0ff0000000000000000ffffffffffffffff00ff0000ffffb2ff0000000000000000000000000000000000000000ffff00f00000000000c0000030fb0030ffffb0ff0000000030fb0000fffffffffffffffff0ff0030fffff3ff0000000030f300000000000030f3000030fb0000ffffb0ff0000000030f30000fffffffffffffffffbff3fffffffffffffffffffffffffffffff3ffffffff3ffffff0030fffff7ff0000000030fb0000fffffffffffffffffbff00f7ffffffff30fb0030bbfbb0fb0000000030fb000030fb0030fbfbb0fb30fb0030bafbb0fb0000000030f300000000000030f3000030fb0000fbfbb0fb0000000030f3000030fb0030ffffb0ff0000000030fb0000ffffffffffffffffb0ff0030ffffb2ff30fb000030fb30fb0000000030fb000030fb0000ffffb0ff0000000030fb0000ffff3ffffffff3ffffff3ff3fffffffffffffffffffffffffbfff3fbfffffbffffff00f2ffffffffbaf33cf3fbfff4f6fffffff3fffffffff7ffb0fffffff7fffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffff7ffffff00f7ffffffff00f302f7beff08feffffffffffffffffffff0bfffffffbfff2ff0030ffffffff0000000030ff0000fffffffffffffffffbff00ffffffffff0000000030f300000000000030f3000030fb0000fffff0ff0000000030f30000ffffbff7fffffbffffff7bffffffffffffffffffffffffffffffb7ffffffffffffff0030ffffffff00000000f0ff0000ffffffffffffffffffff00f3fffff7ffb0fb0030ffffb0ff0000000030fb0000ffffb2ffffffb2ffb0ff0030ffffb2ff0000000000000000000000000000000000fb0000ffffb0ff0000000000f00000b0fb0030ffffb0ffb0fb0030b0fb0030ffffb2ffffffb2ffb0ff0030ffffb2ffb0fb0030ffffb0ff0000000030fb0000b0ffb0b0ffffb0ffb0ff0030ffffb0ff0000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000c0000000fb0000ffffb0ff0000000000f00000ffffb2ffffffb2ffb0ff0030ffffb2ff0000000000000000000000000000000000fb0000ffff30ff0000000000f0000030fb0030ffffb0ff0000000030fb0000fffffffffffffffff0ff0030fffff3ff30fb003030fb30fb0000000030fb000030fb0030ffffb0ff3033003030fb0030fffffffffffffffff3fffffffffffffffffffffffffffffffffffff7fffff7fff0ff0030fffff3ff0000000030fb0000fffffffffffffffff0ff00b0fffff3ffb0fb0030ffffb0ff0000000030fb0000b0fbb0b0ffffb0ffb0fb0030bafbb0fb0000000000000000000000000000000030fb0000ffffb0ff0000000030f3000030fb0030ffffb0ff3033003030fb0030ffffffffffffffffb0ff0030ffffb2ffb0fb0030bafbb0fb0000000030fb000030fb0030ffffb0ffb0fb003030fbb039

private def valid18 (w : BitVec 18) : Bool := edgeCheck mask18 w

set_option maxHeartbeats 10000000 in
private theorem cert18 : Certificate mask18 valid18 0 (2 ^ 18) 124174 := by
  have b0 : Certificate mask18 valid18 0 4096 1759 := by decide +kernel
  have b1 : Certificate mask18 valid18 4096 4096 2635 := by decide +kernel
  have b2 : Certificate mask18 valid18 8192 4096 888 := by decide +kernel
  have b3 : Certificate mask18 valid18 12288 4096 1940 := by decide +kernel
  have b4 : Certificate mask18 valid18 16384 4096 2412 := by decide +kernel
  have b5 : Certificate mask18 valid18 20480 4096 3132 := by decide +kernel
  have b6 : Certificate mask18 valid18 24576 4096 1569 := by decide +kernel
  have b7 : Certificate mask18 valid18 28672 4096 2401 := by decide +kernel
  have b8 : Certificate mask18 valid18 32768 4096 1080 := by decide +kernel
  have b9 : Certificate mask18 valid18 36864 4096 2222 := by decide +kernel
  have b10 : Certificate mask18 valid18 40960 4096 824 := by decide +kernel
  have b11 : Certificate mask18 valid18 45056 4096 1104 := by decide +kernel
  have b12 : Certificate mask18 valid18 49152 4096 2087 := by decide +kernel
  have b13 : Certificate mask18 valid18 53248 4096 2689 := by decide +kernel
  have b14 : Certificate mask18 valid18 57344 4096 974 := by decide +kernel
  have b15 : Certificate mask18 valid18 61440 4096 2106 := by decide +kernel
  have b16 : Certificate mask18 valid18 65536 4096 2083 := by decide +kernel
  have b17 : Certificate mask18 valid18 69632 4096 2751 := by decide +kernel
  have b18 : Certificate mask18 valid18 73728 4096 1049 := by decide +kernel
  have b19 : Certificate mask18 valid18 77824 4096 2196 := by decide +kernel
  have b20 : Certificate mask18 valid18 81920 4096 2460 := by decide +kernel
  have b21 : Certificate mask18 valid18 86016 4096 3116 := by decide +kernel
  have b22 : Certificate mask18 valid18 90112 4096 1842 := by decide +kernel
  have b23 : Certificate mask18 valid18 94208 4096 2645 := by decide +kernel
  have b24 : Certificate mask18 valid18 98304 4096 1486 := by decide +kernel
  have b25 : Certificate mask18 valid18 102400 4096 2362 := by decide +kernel
  have b26 : Certificate mask18 valid18 106496 4096 1015 := by decide +kernel
  have b27 : Certificate mask18 valid18 110592 4096 1683 := by decide +kernel
  have b28 : Certificate mask18 valid18 114688 4096 2252 := by decide +kernel
  have b29 : Certificate mask18 valid18 118784 4096 2886 := by decide +kernel
  have b30 : Certificate mask18 valid18 122880 4096 1397 := by decide +kernel
  have b31 : Certificate mask18 valid18 126976 4096 2281 := by decide +kernel
  have b32 : Certificate mask18 valid18 131072 4096 1458 := by decide +kernel
  have b33 : Certificate mask18 valid18 135168 4096 2460 := by decide +kernel
  have b34 : Certificate mask18 valid18 139264 4096 906 := by decide +kernel
  have b35 : Certificate mask18 valid18 143360 4096 1784 := by decide +kernel
  have b36 : Certificate mask18 valid18 147456 4096 2377 := by decide +kernel
  have b37 : Certificate mask18 valid18 151552 4096 3122 := by decide +kernel
  have b38 : Certificate mask18 valid18 155648 4096 1242 := by decide +kernel
  have b39 : Certificate mask18 valid18 159744 4096 2342 := by decide +kernel
  have b40 : Certificate mask18 valid18 163840 4096 1029 := by decide +kernel
  have b41 : Certificate mask18 valid18 167936 4096 2192 := by decide +kernel
  have b42 : Certificate mask18 valid18 172032 4096 822 := by decide +kernel
  have b43 : Certificate mask18 valid18 176128 4096 1138 := by decide +kernel
  have b44 : Certificate mask18 valid18 180224 4096 1948 := by decide +kernel
  have b45 : Certificate mask18 valid18 184320 4096 2515 := by decide +kernel
  have b46 : Certificate mask18 valid18 188416 4096 950 := by decide +kernel
  have b47 : Certificate mask18 valid18 192512 4096 1952 := by decide +kernel
  have b48 : Certificate mask18 valid18 196608 4096 2083 := by decide +kernel
  have b49 : Certificate mask18 valid18 200704 4096 2731 := by decide +kernel
  have b50 : Certificate mask18 valid18 204800 4096 1019 := by decide +kernel
  have b51 : Certificate mask18 valid18 208896 4096 2197 := by decide +kernel
  have b52 : Certificate mask18 valid18 212992 4096 2456 := by decide +kernel
  have b53 : Certificate mask18 valid18 217088 4096 3106 := by decide +kernel
  have b54 : Certificate mask18 valid18 221184 4096 1833 := by decide +kernel
  have b55 : Certificate mask18 valid18 225280 4096 2619 := by decide +kernel
  have b56 : Certificate mask18 valid18 229376 4096 1327 := by decide +kernel
  have b57 : Certificate mask18 valid18 233472 4096 2303 := by decide +kernel
  have b58 : Certificate mask18 valid18 237568 4096 968 := by decide +kernel
  have b59 : Certificate mask18 valid18 241664 4096 1452 := by decide +kernel
  have b60 : Certificate mask18 valid18 245760 4096 2215 := by decide +kernel
  have b61 : Certificate mask18 valid18 249856 4096 2876 := by decide +kernel
  have b62 : Certificate mask18 valid18 253952 4096 1185 := by decide +kernel
  have b63 : Certificate mask18 valid18 258048 4096 2241 := by decide +kernel
  exact (join (join (join (join (join (join b0 b1) (join b2 b3)) (join (join b4 b5) (join b6 b7))) (join (join (join b8 b9) (join b10 b11)) (join (join b12 b13) (join b14 b15)))) (join (join (join (join b16 b17) (join b18 b19)) (join (join b20 b21) (join b22 b23))) (join (join (join b24 b25) (join b26 b27)) (join (join b28 b29) (join b30 b31))))) (join (join (join (join (join b32 b33) (join b34 b35)) (join (join b36 b37) (join b38 b39))) (join (join (join b40 b41) (join b42 b43)) (join (join b44 b45) (join b46 b47)))) (join (join (join (join b48 b49) (join b50 b51)) (join (join b52 b53) (join b54 b55))) (join (join (join b56 b57) (join b58 b59)) (join (join b60 b61) (join b62 b63))))))

theorem lower18 : 124174 ≤ OMA.S_oeis_a006946.indepNum 18 :=
  A6946Proj.indepNum_lower (witness_safe (good_at cert18)) (witness_card cert18)

end A6946Low18

open OMA.S_oeis_a006946 in
theorem A6946_upper19 : indepNum 19 ≤ 248347 := by
  apply A006946H1.indep_le; intro S hS
  have := A006946H1.prime_case (n := 19) (m := 9) (c := 27594) rfl (by norm_num) (by norm_num) S hS
  norm_num at this; omega

theorem OMA.solution : OMA.R_oeis_a006946_R2_H2_R1_H2_R2.H1 := by
  unfold OMA.R_oeis_a006946_R2_H2_R1_H2_R2.H1
  have h1 := A6946_upper19
  have h2 := A6946Low18.lower18
  omega

