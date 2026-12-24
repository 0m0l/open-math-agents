import OMAStatements.S_mo_272620
import Mathlib

open OMA.S_mo_272620
open scoped BigOperators

namespace OMA.P_mo_272620

def hit (a u : RootA3 × ℕ) : ℤ := if a = u then 1 else 0

def edge (a b u v : RootA3 × ℕ) : ℤ :=
  hit a u * hit b v - hit b u * hit a v

def atRoot (c : RootA3 → ℕ) (r : RootA3) : RootA3 × ℕ := (r, c r)
def nextRoot (c : RootA3 → ℕ) (r : RootA3) : RootA3 × ℕ := (r, c r + 1)

set_option maxHeartbeats 4000000 in
lemma elem_formula (r : RootA3) (s : Bool) (c : RootA3 → ℕ) (u v : RootA3 × ℕ) :
    elemEps2 r s c u v = letterSign s *
      (2 * edge (atRoot c r) (nextRoot c r) u v +
       (match r with
       | .gamma => -edge (atRoot c r) (atRoot c .delta) u v +
                     edge (nextRoot c r) (atRoot c .delta) u v
       | .delta => -edge (atRoot c r) (atRoot c .gamma) u v +
                     edge (nextRoot c r) (atRoot c .gamma) u v -
                     edge (atRoot c r) (atRoot c .eta) u v +
                     edge (nextRoot c r) (atRoot c .eta) u v
       | .eta => -edge (atRoot c r) (atRoot c .delta) u v +
                     edge (nextRoot c r) (atRoot c .delta) u v)) := by
  rcases u with ⟨a,i⟩; rcases v with ⟨b,j⟩
  cases r <;> cases a <;> cases b <;> cases s <;>
    simp [elemEps2, hit, edge, atRoot, nextRoot, cartanA3, letterSign, Prod.mk.injEq] <;>
    split_ifs <;> omega

lemma word_skew (D : WordA3) (c : RootA3 → ℕ) (u v : RootA3 × ℕ) :
    wordEps2Aux D c u v = -wordEps2Aux D c v u := by
  induction D generalizing c with
  | nil => simp [wordEps2Aux]
  | cons l D ih =>
    rcases l with ⟨r,s⟩
    simp only [wordEps2Aux, ih (bumpCount c r), elem_formula]
    cases r <;> simp [edge] <;> ring

def pot (c : RootA3 → ℕ) (u v : RootA3 × ℕ) : ℤ :=
  edge (atRoot c .gamma) (atRoot c .delta) u v +
  edge (atRoot c .delta) (atRoot c .eta) u v

lemma step_parity (r : RootA3) (s : Bool) (c : RootA3 → ℕ) (u v : RootA3 × ℕ) :
    (elemEps2 r s c u v + pot (bumpCount c r) u v - pot c u v) % 2 = 0 := by
  cases r <;> cases s <;>
    simp [elem_formula, pot, bumpCount, atRoot, nextRoot, letterSign, edge] <;>
    ring_nf <;> omega

lemma final_bump (c : RootA3 → ℕ) (r : RootA3) (s : Bool) (D : WordA3) :
    (fun a => bumpCount c r a + rootCount D a) =
      (fun a => c a + rootCount ((r,s)::D) a) := by
  funext a
  by_cases h : a = r
  · subst a; simp [bumpCount, rootCount]; omega
  · have h' : r ≠ a := Ne.symm h
    simp [bumpCount, rootCount, h, h']

lemma word_parity (D : WordA3) (c : RootA3 → ℕ) (u v : RootA3 × ℕ) :
    (wordEps2Aux D c u v + pot (fun r => c r + rootCount D r) u v - pot c u v) % 2 = 0 := by
  induction D generalizing c with
  | nil => simp [wordEps2Aux, rootCount]
  | cons l D ih =>
    rcases l with ⟨r,s⟩
    have h := ih (bumpCount c r)
    rw [final_bump c r s D] at h
    have h' := step_parity r s c u v
    simp only [wordEps2Aux]
    omega

lemma pot_zero (c : RootA3 → ℕ) (u v : RootA3 × ℕ) (h : v.2 ≠ c v.1) :
    pot c u v = 0 := by
  have hh (r : RootA3) : hit (atRoot c r) v = 0 := by
    unfold hit atRoot
    split
    · rename_i he; rw [← he] at h; exact False.elim (h rfl)
    · rfl
  simp [pot, edge, hh]

lemma word_valid (D : WordA3) : ValidSeed (wordSeed D) := by
  constructor
  · intro u v
    exact word_skew D _ _ _
  · intro u k h
    have hk : k.val.2 ≠ 0 ∧ k.val.2 ≠ rootCount D k.val.1 := by
      simpa [wordSeed] using h
    have h' := word_parity D (fun _ => 0) u.val k.val
    rw [pot_zero _ _ _ (by simpa using hk.2), pot_zero _ _ _ hk.1] at h'
    simpa [wordSeed, wordEps2] using h'

def corr (x y : ℤ) : ℤ := if 0 ≤ x then x / 2 * max 0 y else x / 2 * max 0 (-y)

lemma corr_double (a b : ℤ) : corr (2*a) (2*b) =
    2 * (if 0 ≤ a then a * max 0 b else a * max 0 (-b)) := by
  have hd : (2*a) / 2 = a := by omega
  unfold corr
  rw [hd]
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  all_goals
    simp only [show (0:ℤ) ≤ 2*a ↔ 0 ≤ a by omega, ha, if_true, if_false]
    first
    | rw [max_eq_right (show 0 ≤ 2*b by omega), max_eq_right (show 0 ≤ b by omega)]; ring
    | rw [max_eq_left (show 2*b ≤ 0 by omega), max_eq_left (show b ≤ 0 by omega)]; ring
    | rw [max_eq_right (show 0 ≤ -(2*b) by omega), max_eq_right (show 0 ≤ -b by omega)]; ring
    | rw [max_eq_left (show -(2*b) ≤ 0 by omega), max_eq_left (show -b ≤ 0 by omega)]; ring

lemma corr_skew (x y : ℤ) (hx : x % 2 = 0) (hy : y % 2 = 0) :
    corr x y = -corr (-y) (-x) := by
  obtain ⟨a,ha⟩ : ∃ a : ℤ, x = 2*a := ⟨x/2, by omega⟩
  obtain ⟨b,hb⟩ : ∃ b : ℤ, y = 2*b := ⟨y/2, by omega⟩
  rw [ha,hb,show -(2*a) = 2*(-a) by ring,show -(2*b) = 2*(-b) by ring]
  simp only [corr_double]
  by_cases ha0 : a = 0
  · subst a; simp
  by_cases hb0 : b = 0
  · subst b; simp
  simp only [max_def]
  split_ifs <;> (first | omega | ring)

lemma corr_anti (x y : ℤ) (hx : x % 2 = 0) (hy : y % 2 = 0) :
    corr (-x) (-y) = -corr x y := by
  obtain ⟨a,ha⟩ : ∃ a : ℤ, x = 2*a := ⟨x/2, by omega⟩
  obtain ⟨b,hb⟩ : ∃ b : ℤ, y = 2*b := ⟨y/2, by omega⟩
  rw [ha,hb,show -(2*a) = 2*(-a) by ring,show -(2*b) = 2*(-b) by ring]
  simp only [corr_double, neg_neg]
  rcases lt_trichotomy a 0 with h|h|h
  · simp only [if_neg (show ¬0 ≤ a by omega), if_pos (show 0 ≤ -a by omega)]; ring
  · subst a; simp
  · simp only [if_pos (show 0 ≤ a by omega), if_neg (show ¬0 ≤ -a by omega)]; ring

lemma corr_even (x y : ℤ) (hx : x % 2 = 0) (hy : y % 2 = 0) :
    corr x y % 2 = 0 := by
  obtain ⟨a,ha⟩ : ∃ a : ℤ, x = 2*a := ⟨x/2, by omega⟩
  obtain ⟨b,hb⟩ : ∃ b : ℤ, y = 2*b := ⟨y/2, by omega⟩
  rw [ha,hb,corr_double]
  omega

lemma mut_formula {V : Type} [DecidableEq V] (S : Seed V) (k u v : V) :
    (mutateSeed S k).eps2 u v =
      if u = k ∨ v = k then -S.eps2 u v else S.eps2 u v + corr (S.eps2 u k) (S.eps2 k v) := by
  simp only [mutateSeed, mutateEps2, corr]
  split <;> first | rfl | (split <;> rfl)

lemma mutate_valid {V : Type} [DecidableEq V] (S : Seed V) (k : V)
    (h : ValidSeed S) (hk : S.isFrozen k = false) :
    ValidSeed (mutateSeed S k) ∧ mutateSeed (mutateSeed S k) k = S := by
  obtain ⟨hs,he⟩ := h
  have ex : ∀ u, S.eps2 u k % 2 = 0 := fun u => he u k hk
  have ey (v : V) : S.eps2 k v % 2 = 0 := by rw [hs k v]; have := ex v; omega
  constructor
  · constructor
    · intro u v
      rw [mut_formula,mut_formula]
      have hsu := hs u v
      by_cases hu : u = k ∨ v = k
      · have hv : v = k ∨ u = k := Or.symm hu
        rw [if_pos hu, if_pos hv]
        omega
      · have hv : ¬ (v = k ∨ u = k) := fun hh => hu (Or.symm hh)
        rw [if_neg hu, if_neg hv]
        have hc := corr_skew _ _ (ex u) (ey v)
        rw [← hs v k, ← hs k u] at hc
        omega
    · intro u v hv
      have h0 := he u v hv
      rw [mut_formula]
      split
      · omega
      · have := corr_even _ _ (ex u) (ey v); omega
  · have hneg (u v : V) (g : u = k ∨ v = k) :
        (mutateSeed S k).eps2 u v = -S.eps2 u v := by rw [mut_formula,if_pos g]
    have ee : (mutateSeed (mutateSeed S k) k).eps2 = S.eps2 := by
      funext u v
      rw [mut_formula]
      split
      · rename_i h; rw [hneg _ _ h]; simp
      · rename_i h
        rw [mut_formula,if_neg h,hneg u k (Or.inr rfl),hneg k v (Or.inl rfl)]
        have hh := corr_anti _ _ (ex u) (ey v)
        omega
    cases S with
    | mk fr ep => exact congrArg (Seed.mk fr) ee

lemma commute_bump (c : RootA3 → ℕ) :
    bumpCount (bumpCount c .eta) .gamma = bumpCount (bumpCount c .gamma) .eta := by
  funext r; cases r <;> rfl

lemma commute_aux (A B : WordA3) (s t : Bool) (c : RootA3 → ℕ) (u v : RootA3 × ℕ) :
    wordEps2Aux (A ++ [(.eta,s),(.gamma,t)] ++ B) c u v =
    wordEps2Aux (A ++ [(.gamma,t),(.eta,s)] ++ B) c u v := by
  induction A generalizing c with
  | nil =>
    simp only [List.nil_append,List.cons_append,wordEps2Aux,commute_bump,elem_formula]
    simp [atRoot,nextRoot,bumpCount]
    ring
  | cons l A ih =>
    rcases l with ⟨r,sg⟩
    simp only [List.cons_append, wordEps2Aux]
    rw [ih]

lemma commute_count (A B : WordA3) (s t : Bool) (r : RootA3) :
    rootCount (A ++ [(.eta,s),(.gamma,t)] ++ B) r =
    rootCount (A ++ [(.gamma,t),(.eta,s)] ++ B) r := by
  induction A with
  | nil => cases r <;> simp [rootCount] <;> omega
  | cons l A ih =>
    rcases l with ⟨a,sg⟩
    simp only [List.cons_append,rootCount]
    rw [ih]

lemma sum_hit (F : Finset (RootA3 × ℕ)) (a : RootA3 × ℕ) (ha : a ∈ F) :
    ∑ v ∈ F, hit a v = 1 := by
  rw [Finset.sum_eq_single a]
  · simp [hit]
  · intro b hb hne; simp [hit, Ne.symm hne]
  · intro hn; contradiction

lemma sum_edge (F : Finset (RootA3 × ℕ)) (a b u : RootA3 × ℕ)
    (ha : a ∈ F) (hb : b ∈ F) :
    ∑ v ∈ F, edge a b u v = hit a u - hit b u := by
  simp only [edge, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_hit F _ ha, sum_hit F _ hb, mul_one]

lemma row_elem (F : Finset (RootA3 × ℕ)) (r : RootA3) (s : Bool)
    (c : RootA3 → ℕ) (u : RootA3 × ℕ)
    (h : ∀ a, atRoot c a ∈ F) (hn : nextRoot c r ∈ F) :
    ∑ v ∈ F, elemEps2 r s c u v =
    letterSign s * ((if r = .delta then 0 else 1) * (hit (atRoot c r) u - hit (nextRoot c r) u)) := by
  cases r <;>
    simp only [elem_formula, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, ← Finset.mul_sum, sum_edge F _ _ _ (h _) (h _),
      sum_edge F _ _ _ (h _) hn, sum_edge F _ _ _ hn (h _)] <;>
    simp <;> ring <;> simp

lemma row_elem_bound (F : Finset (RootA3 × ℕ)) (r : RootA3) (s : Bool)
    (c : RootA3 → ℕ) (u : RootA3 × ℕ)
    (h : ∀ a, atRoot c a ∈ F) (hn : nextRoot c r ∈ F) :
    |∑ v ∈ F, elemEps2 r s c u v| ≤ hit (atRoot c r) u + hit (nextRoot c r) u := by
  rw [row_elem F r s c u h hn]
  cases r <;> cases s <;> simp [letterSign, hit] <;> split_ifs <;> decide

def rowBound (c f : RootA3 → ℕ) (u : RootA3 × ℕ) : ℤ :=
  (if c u.1 ≤ u.2 ∧ u.2 < f u.1 then 1 else 0) +
  (if c u.1 < u.2 ∧ u.2 ≤ f u.1 then 1 else 0)

lemma bound_step (c : RootA3 → ℕ) (r : RootA3) (s : Bool) (D : WordA3)
    (u : RootA3 × ℕ) :
    rowBound c (fun a => c a + rootCount ((r,s)::D) a) u =
    hit (atRoot c r) u + hit (nextRoot c r) u +
    rowBound (bumpCount c r) (fun a => c a + rootCount ((r,s)::D) a) u := by
  rcases u with ⟨a,i⟩
  by_cases hh : a = r
  · subst a
    simp only [rowBound, hit, atRoot, nextRoot, Prod.mk.injEq, true_and,
      bumpCount, rootCount, if_pos rfl]
    split_ifs <;> omega
  · have hh' : r ≠ a := Ne.symm hh
    simp [rowBound, hit, atRoot, nextRoot, bumpCount, hh, hh']

lemma row_bound (D : WordA3) (c : RootA3 → ℕ) (u : RootA3 × ℕ)
    (F : Finset (RootA3 × ℕ))
    (h : ∀ a i, c a ≤ i → i ≤ c a + rootCount D a → (a,i) ∈ F) :
    |∑ v ∈ F, wordEps2Aux D c u v| ≤ rowBound c (fun a => c a + rootCount D a) u := by
  induction D generalizing c with
  | nil => simp [wordEps2Aux, rowBound, rootCount] <;> split_ifs <;> omega
  | cons l D ih =>
    rcases l with ⟨r,s⟩
    have h₀ : ∀ a, atRoot c a ∈ F := fun a => h a _ le_rfl (by omega)
    have hn : nextRoot c r ∈ F := h r _ (by omega) (by simp [nextRoot, rootCount] <;> omega)
    have hb (a : RootA3) : c a ≤ bumpCount c r a := by unfold bumpCount; split <;> omega
    have ht (a : RootA3) : bumpCount c r a + rootCount D a = c a + rootCount ((r,s)::D) a :=
      congrFun (final_bump c r s D) a
    have h' := ih (bumpCount c r) (fun a i lo hi => h a i (by have := hb a; omega) (by rw [ht] at hi; exact hi))
    rw [final_bump c r s D] at h'
    have he := row_elem_bound F r s c u h₀ hn
    rw [bound_step]
    simp only [wordEps2Aux, Finset.sum_add_distrib]
    have := abs_add_le (∑ v ∈ F, elemEps2 r s c u v) (∑ v ∈ F, wordEps2Aux D (bumpCount c r) u v)
    omega

def vertices (D : WordA3) : Finset (RootA3 × ℕ) :=
  ({RootA3.gamma, RootA3.delta, RootA3.eta} : Finset RootA3).biUnion
    (fun r => (Finset.range (rootCount D r + 1)).image (fun i => (r,i)))

lemma mem_vertices (D : WordA3) (v : RootA3 × ℕ) :
    v ∈ vertices D ↔ v.2 ≤ rootCount D v.1 := by
  rcases v with ⟨a,i⟩
  constructor
  · intro h
    simp only [vertices,Finset.mem_biUnion,Finset.mem_image,Finset.mem_range] at h
    obtain ⟨r,hr,j,hj,he⟩ := h
    cases he
    change i ≤ rootCount D a
    omega
  · intro h
    change i ≤ rootCount D a at h
    simp only [vertices,Finset.mem_biUnion,Finset.mem_image,Finset.mem_range]
    refine ⟨a, ?_, i, by omega, rfl⟩
    cases a <;> simp

instance (D : WordA3) : Fintype (WordVertex D) :=
  Fintype.subtype (vertices D) (mem_vertices D)

lemma frozen_bound (D : WordA3) (u : WordVertex D)
    (h : (wordSeed D).isFrozen u = true) :
    |∑ v : WordVertex D, (wordSeed D).eps2 u v| ≤ 1 := by
  have h' := row_bound D (fun _ => 0) u.val (vertices D)
    (fun a i _ hi => (mem_vertices D (a,i)).2 (by simpa using hi))
  have h'' : u.val.2 = 0 ∨ u.val.2 = rootCount D u.val.1 := by simpa [wordSeed] using h
  have hh : rowBound (fun _ => 0) (fun a => 0 + rootCount D a) u.val ≤ 1 := by
    rcases h'' with h0 | h1
    · simp [rowBound, h0] <;> split_ifs <;> omega
    · simp [rowBound, h1] <;> split_ifs <;> omega
  have heq : (∑ v : WordVertex D, (wordSeed D).eps2 u v) =
      ∑ v ∈ vertices D, wordEps2Aux D (fun _ => 0) u.val v := by
    exact (Finset.sum_subtype (vertices D) (mem_vertices D) _).symm
  rw [heq]
  omega

lemma nonreal (D : WordA3) (I : SeedIso (mutateSeed (wordSeed wordD1) vDelta1) (wordSeed D)) : False := by
  let e : WordVertex wordD1 ≃ WordVertex D := ⟨I.toFun, I.invFun, I.left_inv, I.right_inv⟩
  have hf : (wordSeed D).isFrozen (I.toFun vDelta0) = true := I.map_frozen vDelta0
  have hb := frozen_bound D (I.toFun vDelta0) hf
  have he : (∑ v : WordVertex wordD1, (mutateSeed (wordSeed wordD1) vDelta1).eps2 vDelta0 v) =
      ∑ v : WordVertex D, (wordSeed D).eps2 (I.toFun vDelta0) v :=
    Fintype.sum_equiv e _ _ (fun v => (I.map_eps2 vDelta0 v).symm)
  have hv : (∑ v : WordVertex wordD1, (mutateSeed (wordSeed wordD1) vDelta1).eps2 vDelta0 v) = 2 := by
    decide +kernel
  rw [← he,hv] at hb
  norm_num at hb

end OMA.P_mo_272620

open OMA.P_mo_272620

theorem OMA.solution : type_of% @OMA.S_mo_272620.main := by
  refine ⟨fun S k h hk => mutate_valid S k h hk, word_valid, ?_, ?_, ?_, ?_⟩
  · intro A B s t
    exact ⟨commute_count A B s t, fun u v => commute_aux A B s t _ u v⟩
  · decide +kernel
  · decide +kernel
  · exact nonreal
