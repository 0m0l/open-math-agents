import OMAStatements.S_oeis_a346115

open OMA.S_oeis_a346115

namespace OMA.P_oeis_a346115

def masks : List (ℕ × ℕ) :=
  [(7, 23), (11, 571), (19, 199411), (23, 340831), (31, 303908791), (37, 96068509339), (41, 1870503675703), (43, 3678700564051), (47, 4626135339999), (53, 5310023542746835), (59, 156326468341437115), (61, 1662926210933060155), (67, 61808106872519771731), (71, 20052041432995567487), (73, 9059857384996697084767), (79, 89932533647391829339959), (83, 2911111237809585785085595)]

def validMask (pm : ℕ × ℕ) : Prop :=
  0 < pm.1 ∧ ∀ a : Fin pm.1, pm.2 / 2 ^ (a.val ^ 2 % pm.1) % 2 = 1

set_option maxHeartbeats 0 in
theorem masks_valid (pm : ℕ × ℕ) (hm : pm ∈ masks) : validMask pm := by
  simp only [masks, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold validMask <;> decide

def modCheck (y : ℕ) (pm : ℕ × ℕ) : Bool :=
  decide (pm.2 / 2 ^ ((15697403475 ^ 2 % pm.1 + pm.1 - y ^ 4 % pm.1) % pm.1) % 2 = 1)

theorem check_sound (x y : ℕ) (h : x ^ 2 + y ^ 4 = 15697403475 ^ 2)
    (pm : ℕ × ℕ) (hv : validMask pm) : modCheck y pm = true := by
  rcases pm with ⟨p, m⟩
  obtain ⟨hp, hv⟩ := hv
  have ha := Nat.mod_lt (x ^ 2) hp
  have hb := Nat.mod_lt (y ^ 4) hp
  have he := congrArg (fun n : ℕ => n % p) h
  change (x ^ 2 + y ^ 4) % p = 15697403475 ^ 2 % p at he
  rw [Nat.add_mod_eq_ite] at he
  have hr : (15697403475 ^ 2 % p + p - y ^ 4 % p) % p = x ^ 2 % p := by
    split at he
    · have hh : 15697403475 ^ 2 % p + p - y ^ 4 % p = x ^ 2 % p := by omega
      rw [hh, Nat.mod_eq_of_lt ha]
    · have hh : 15697403475 ^ 2 % p + p - y ^ 4 % p = x ^ 2 % p + p := by omega
      rw [hh]
      simp [Nat.mod_eq_of_lt ha]
  have hmask := hv ⟨x % p, Nat.mod_lt x hp⟩
  change m / 2 ^ ((x % p) ^ 2 % p) % 2 = 1 at hmask
  rw [← Nat.pow_mod] at hmask
  unfold modCheck
  simp only [decide_eq_true_eq]
  rw [hr]
  exact hmask

theorem multiple_six (x y : ℕ) (h : x ^ 2 + y ^ 4 = 15697403475 ^ 2) : y % 6 = 0 := by
  have hv : validMask (48, 77343031827) := by unfold validMask; decide
  have hh := check_sound x y h (48, 77343031827) hv
  have hres : ∀ a : Fin 48, modCheck a.val (48, 77343031827) = true → a.val % 6 = 0 := by decide
  have hh' : modCheck (y % 48) (48, 77343031827) = true := by
    unfold modCheck at *
    rw [← Nat.pow_mod]
    exact hh
  have hz := hres ⟨y % 48, Nat.mod_lt y (by decide)⟩ hh'
  change y % 48 % 6 = 0 at hz
  omega

def good (j : ℕ) : Bool :=
  masks.all (modCheck (6*j))

def allowed (j : ℕ) : Prop :=
  j = 0 ∨ j = 14450 ∨ j = 15368 ∨ j = 17255 ∨ j = 17854 ∨ j = 18785 ∨ j = 20358

def leaf (j : ℕ) : Bool :=
  !good j || decide (j = 0 ∨ j = 14450 ∨ j = 15368 ∨ j = 17255 ∨ j = 17854 ∨ j = 18785 ∨ j = 20358)

def block : ℕ → ℕ → Bool
  | 0, lo => leaf lo
  | n+1, lo => block n lo && block n (lo + 2^n)

theorem block_sound (n lo j : ℕ) (hl : lo ≤ j) (hu : j < lo + 2^n)
    (hc : block n lo = true) : leaf j = true := by
  induction n generalizing lo with
  | zero =>
    have : j = lo := by simp at hu; omega
    subst j
    exact hc
  | succ n ih =>
    simp only [block, Bool.and_eq_true] at hc
    rw [pow_succ] at hu
    by_cases hj : j < lo + 2^n
    · exact ih lo hl hj hc.1
    · exact ih (lo + 2^n) (by omega) (by omega) hc.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem blocks (i : ℕ) (hi : i < 21) : block 10 (i*1024) = true := by
  interval_cases i <;> decide

theorem candidates (x y : ℕ) (hy : 0 < y)
    (h : x ^ 2 + y ^ 4 = 15697403475 ^ 2) :
    y = 86700 ∨ y = 92208 ∨ y = 103530 ∨ y = 107124 ∨ y = 112710 ∨ y = 122148 := by
  have hb : y < 125290 := by
    by_contra! hn
    have hh := pow_le_pow_left' hn 4
    norm_num at hh
    omega
  have hm := multiple_six x y h
  let j := y / 6
  have hj : y = 6*j := by dsimp [j]; omega
  have hjb : j < 20882 := by omega
  have hg : good j = true := by
    unfold good
    apply List.all_eq_true.mpr
    intro pm hp
    rw [← hj]
    exact check_sound x y h pm (masks_valid pm hp)
  have hl := block_sound 10 (j/1024*1024) j (by omega) (by norm_num; omega)
    (blocks (j/1024) (by omega))
  unfold leaf at hl
  rw [hg] at hl
  simp at hl
  omega

def pairs : Finset (ℕ × ℕ) :=
  {(13780596525, 86700), (13195420077, 92208), (11468350875, 103530),
    (10710751443, 107124), (9221086875, 112710), (4878327597, 122148)}

end OMA.P_oeis_a346115

open OMA.P_oeis_a346115

theorem OMA.solution : type_of% @OMA.S_oeis_a346115.main := by
  refine ⟨15697403475, by decide, by decide, ?_⟩
  have he : {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 4 = 15697403475 ^ 2} =
      (pairs : Set (ℕ × ℕ)) := by
    ext ⟨x,y⟩
    simp only [Set.mem_setOf_eq, Finset.mem_coe, pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hx,hy,h⟩
      have hc := candidates x y hy h
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num at h ⊢
      · have hs : x ^ 2 = 13780596525 ^ 2 := by norm_num; omega
        have hx' : x = 13780596525 := (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp hs
        simp [hx']
      · have hs : x ^ 2 = 13195420077 ^ 2 := by norm_num; omega
        have hx' : x = 13195420077 := (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp hs
        simp [hx']
      · have hs : x ^ 2 = 11468350875 ^ 2 := by norm_num; omega
        have hx' : x = 11468350875 := (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp hs
        simp [hx']
      · have hs : x ^ 2 = 10710751443 ^ 2 := by norm_num; omega
        have hx' : x = 10710751443 := (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp hs
        simp [hx']
      · have hs : x ^ 2 = 9221086875 ^ 2 := by norm_num; omega
        have hx' : x = 9221086875 := (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp hs
        simp [hx']
      · have hs : x ^ 2 = 4878327597 ^ 2 := by norm_num; omega
        have hx' : x = 4878327597 := (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp hs
        simp [hx']
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> decide
  rw [he, Set.ncard_coe_finset]
  decide
