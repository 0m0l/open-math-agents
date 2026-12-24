import OMAStatements.S_mo_372985
import Mathlib

open OMA.S_mo_372985
namespace LeviProof
variable {d r m : ℕ} {R : RootDatum d r} {I : Fin r → Bool}

lemma linear (x y z : Fin d → ℤ) (c : ℤ) :
    pairZ (fun k => x k + c * y k) z = pairZ x z + c * pairZ y z := by
  induction d with
  | zero => simp [pairZ]
  | succ d ih =>
    simp only [pairZ]
    rw [ih (fun i => x i.succ) (fun i => y i.succ) (fun i => z i.succ)]
    ring

lemma shift (x y z t : Fin d → ℤ) (h : ∀ k, x k = y k + z k) :
    pairZ x t = pairZ y t + pairZ z t := by
  simpa [← funext h] using linear y z t 1

lemma sums (f : Fin m → ℚ) : sumQ f = ∑ i, f i := by
  induction m with
  | zero => simp [sumQ]
  | succ m ih => rw [sumQ, ih, Fin.sum_univ_succ]

lemma comp (A B : Fin m → Fin m → ℚ) (v : Fin m → ℚ) (p : Fin m) :
    matVec A (matVec B v) p = ∑ q, matMul A B p q * v q := by
  simp only [matVec, matMul, sums, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

lemma comm (V : FinLeviMod R I m) (i : Fin r) (hi : I i = true)
    (l : Fin d → ℤ) (v : Fin m → ℚ) (hv : IsWeightVec V l v) (p : Fin m) :
    matVec (V.E i) (matVec (V.F i) v) p - matVec (V.F i) (matVec (V.E i) v) p =
      (pairZ l (R.coroot i) : ℚ) * v p := by
  rw [comp, comp, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul, sub_eq_add_neg, V.comm_EF i hi, ite_mul, zero_mul]
  simp
  by_cases h : v p = 0
  · simp [h]
  · simp [hv p h]

lemma dom (V : FinLeviMod R I m) (l v) (h : IsHighestWeightVec V l v) :
    IsLeviDominant R I l := by
  intro i hi
  by_contra! hn
  obtain ⟨p,hp⟩ := h.1
  obtain ⟨q,_,hq⟩ := Finset.exists_min_image Finset.univ
    (fun j => pairZ (V.wt j) (R.coroot i)) ⟨p, Finset.mem_univ _⟩
  let b := pairZ (V.wt q) (R.coroot i)
  suffices bad : ∀ n : ℕ, ∀ (x : Fin d → ℤ) (u : Fin m → ℚ) (c : ℚ),
      IsNonzeroVec u → IsWeightVec V x u → pairZ x (R.coroot i) < 0 →
      pairZ x (R.coroot i) ≤ b + n → c ≤ 0 →
      (∀ j, matVec (V.F i) (matVec (V.E i) u) j = c * u j) → False by
    apply bad (pairZ l (R.coroot i) - b).toNat l v 0 h.1 h.2.1 hn (by omega) le_rfl
    intro j
    have e : matVec (V.E i) v = fun _ => 0 := funext (h.2.2 i hi)
    rw [e]
    simp [matVec, sums]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x u c hu hx neg bound hc he
    let w := matVec (V.F i) u
    let a : ℚ := pairZ x (R.coroot i) + c
    have ha : a < 0 := add_neg_of_neg_of_nonpos (by exact_mod_cast neg) hc
    have ew (j) : matVec (V.E i) w j = a * u j := by
      have eq := comm V i hi x u hx j
      rw [he] at eq
      unfold w a
      rw [add_mul]
      linarith
    have hw : IsNonzeroVec w := by
      by_contra hh
      unfold IsNonzeroVec at hh
      push Not at hh
      obtain ⟨j,hj⟩ := hu
      have nz := mul_ne_zero ha.ne hj
      rw [← ew] at nz
      exact nz (by simp [matVec, sums, hh])
    let y := fun k => x k - R.alpha i k
    have hy : IsWeightVec V y w := by
      intro j hj
      by_contra ne
      apply hj
      unfold w matVec
      rw [sums]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : u k = 0
      · simp [hk]
      by_cases hf : V.F i j k = 0
      · simp [hf]
      apply False.elim
      apply ne
      funext t
      exact eq_sub_iff_add_eq.mpr ((V.F_shift i hi j k hf t).trans (congrFun (hx k hk) t))
    have step := shift x y (R.alpha i) (R.coroot i) (by intro k; simp [y])
    rw [R.diag_two] at step
    obtain ⟨j,hj⟩ := id hw
    have low : b ≤ pairZ y (R.coroot i) := by
      rw [← hy j hj]
      exact hq j (Finset.mem_univ _)
    apply ih (n-1) (by omega) y w a hw hy (by omega) (by omega) ha.le
    intro k
    change matVec (V.F i) (matVec (V.E i) w) k = a * matVec (V.F i) u k
    rw [show matVec (V.E i) w = fun j => a * u j from funext ew]
    simp only [matVec, sums, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

def unitV (p : Fin m) : Fin m → ℚ := fun j => if j = p then 1 else 0

lemma column (A : Fin m → Fin m → ℚ) (p j : Fin m) :
    matVec A (unitV p) j = A j p := by
  simp [matVec, sums, unitV]

lemma topVec (V : FinLeviMod R I m) (p : Fin m)
    (h : ∀ i, I i = true → ∀ j, V.E i j p = 0) :
    IsHighestWeightVec V (V.wt p) (unitV p) := by
  refine ⟨⟨p, by simp [unitV]⟩, ?_, ?_⟩
  · intro j hj
    by_cases e : j = p
    · rw [e]
    · simp [unitV,e] at hj
  · intro i hi j
    rw [column, h i hi]

lemma trivialMod (R : RootDatum d r) (I : Fin r → Bool) (hm : 2 ≤ m) :
    ∃ W : FinLeviMod R I m, ¬IsIrreducible W := by
  have zeroPair (z : Fin d → ℤ) : pairZ (fun _ => 0) z = 0 := by
    simpa using linear (fun _ => 0) (fun _ => 0) z 1
  let W : FinLeviMod R I m := {
    wt := fun _ _ => 0
    E := fun _ _ _ => 0
    F := fun _ _ _ => 0
    E_shift := by simp
    F_shift := by simp
    comm_EF := by simp [matMul, sums, zeroPair] }
  let p : Fin m := ⟨0, by omega⟩
  let q : Fin m := ⟨1, by omega⟩
  let U : LeviSubmodule W := {
    mem := fun u => u p = 0
    zero_mem := rfl
    add_mem := by intro u v hu hv; simp [hu,hv]
    smul_mem := by intro c u hu; simp [hu]
    E_mem := by simp [W, matVec, sums]
    F_mem := by simp [W, matVec, sums] }
  refine ⟨W, fun h => ?_⟩
  rcases h.2 U with z | all
  · have eq := z (unitV q) (by change unitV q p = 0; simp [unitV,p,q]) q
    simp [unitV] at eq
  · have eq : (1 : ℚ) = 0 := all (fun _ => 1)
    contradiction

variable {n : ℕ}

def up (p q : Fin (n+1)) : ℚ := if p.val + 1 = q.val then 1 else 0
def coeff (n k : ℕ) : ℚ := k * ((n : ℚ) + 1 - k)
def down (p q : Fin (n+1)) : ℚ := if p.val = q.val + 1 then coeff n p.val else 0

lemma upRow (p : Fin (n+1)) (v : Fin (n+1) → ℚ) :
    matVec up v p = if h : p.val < n then v ⟨p.val+1, by omega⟩ else 0 := by
  rw [matVec,sums]
  split
  next h =>
    rw [Finset.sum_eq_single_of_mem (⟨p.val+1, by omega⟩ : Fin (n+1)) (Finset.mem_univ _)]
    · simp [up]
    · intro j _ hj
      simp only [ne_eq, Fin.ext_iff] at hj
      simp [up, show p.val + 1 ≠ j.val by omega]
  next h =>
    apply Finset.sum_eq_zero
    intro j _
    simp [up, show p.val + 1 ≠ j.val by omega]

lemma products (p q : Fin (n+1)) :
    matMul up down p q = (if p = q then coeff n (p.val+1) else 0) ∧
    matMul down up p q = (if p = q then coeff n p.val else 0) := by
  constructor
  · change matVec up (fun j => down j q) p = _
    rw [upRow]
    split
    · simp [down, Fin.ext_iff]
    · have hp : p.val = n := by omega
      simp [hp, coeff]
  · rw [matMul,sums]
    by_cases h : p.val = 0
    · have hz (j : Fin (n+1)) : down p j = 0 := by simp [down,h]
      simp [hz,coeff,h]
    · rw [Finset.sum_eq_single_of_mem (⟨p.val-1, by omega⟩ : Fin (n+1)) (Finset.mem_univ _)]
      · simp [down,up, Nat.sub_add_cancel (show 1 ≤ p.val by omega), Fin.ext_iff]
      · intro j _ hj
        simp only [ne_eq, Fin.ext_iff] at hj
        simp [down, show p.val ≠ j.val + 1 by omega]

lemma onlyRoot (i : Fin 2) (hi : gl2x1Subset i = true) : i = 0 := by
  fin_cases i <;> first | rfl | contradiction

lemma pairing (l : Fin 3 → ℤ) : pairZ l (gl3Datum.coroot 0) = l 0 - l 1 := by
  change l 0 * 1 + (l 1 * (-1) + (l 2 * 0 + 0)) = _
  ring

def rep (l : Fin 3 → ℤ) (hn : (n : ℤ) = l 0 - l 1) :
    FinLeviMod gl3Datum gl2x1Subset (n+1) where
  wt p k := l k - p.val * gl3Datum.alpha 0 k
  E _ := up
  F _ := down
  E_shift := by
    intro i hi p q h k
    rw [onlyRoot i hi]
    have e : q.val = p.val + 1 := by by_contra ne; simp [up, Ne.symm ne] at h
    rw [e]
    push_cast
    ring
  F_shift := by
    intro i hi p q h k
    rw [onlyRoot i hi]
    have e : p.val = q.val + 1 := by by_contra ne; simp [down, ne] at h
    rw [e]
    push_cast
    ring
  comm_EF := by
    intro i hi p q
    rw [onlyRoot i hi, (products p q).1, (products p q).2]
    split
    · rw [pairing]
      change _ = ((l 0 - (p.val : ℤ) * 1 - (l 1 - (p.val : ℤ) * (-1)) : ℤ) : ℚ)
      have e : (n : ℚ) = (l 0 : ℚ) - l 1 := by exact_mod_cast hn
      unfold coeff
      push_cast
      rw [e]
      ring
    · simp

lemma normalize {V : FinLeviMod R I m} (U : LeviSubmodule V)
    (u v : Fin m → ℚ) (hu : U.mem u) (c : ℚ) (hc : c ≠ 0)
    (eq : ∀ j, u j = c * v j) : U.mem v := by
  have e : (fun j => c⁻¹ * u j) = v := by
    funext j
    rw [eq, inv_mul_cancel_left₀ hc]
  exact e ▸ U.smul_mem c⁻¹ u hu

lemma firstVec (l : Fin 3 → ℤ) (hn : (n : ℤ) = l 0 - l 1)
    (U : LeviSubmodule (rep l hn)) (k : ℕ) (u : Fin (n+1) → ℚ)
    (hu : U.mem u) (nz : IsNonzeroVec u) (bound : ∀ j : Fin (n+1), k < j.val → u j = 0) :
    U.mem (unitV 0) := by
  induction k generalizing u with
  | zero =>
    obtain ⟨j,hj⟩ := nz
    have ej : j = 0 := Fin.ext (by
      change j.val = 0
      by_contra ne
      exact hj (bound j (by omega)))
    subst j
    apply normalize U u _ hu _ hj
    intro i
    by_cases h : i = 0
    · simp [h, unitV]
    · simp [unitV, h, bound i (Nat.pos_of_ne_zero (fun e => h (Fin.ext e)))]
  | succ k ih =>
    by_cases h : ∀ j : Fin (n+1), k < j.val → u j = 0
    · exact ih u hu nz h
    push Not at h
    obtain ⟨j,hj,ne⟩ := h
    apply ih (matVec up u) (U.E_mem 0 rfl u hu)
    · let i : Fin (n+1) := ⟨j.val-1, by omega⟩
      have hi : i.val < n := by dsimp [i]; omega
      refine ⟨i, ?_⟩
      rw [upRow, dif_pos hi]
      convert ne using 2
      apply Fin.ext
      change j.val - 1 + 1 = j.val
      omega
    · intro i hi
      rw [upRow]
      split
      · apply bound
        dsimp
        omega
      · rfl

lemma generate (l : Fin 3 → ℤ) (hn : (n : ℤ) = l 0 - l 1)
    (U : LeviSubmodule (rep l hn)) (h : U.mem (unitV 0)) :
    ∀ j, U.mem (unitV j) := by
  rintro ⟨j,hj⟩
  induction j with
  | zero => exact h
  | succ j ih =>
    let p : Fin (n+1) := ⟨j, by omega⟩
    have hp : U.mem (unitV p) := ih p.isLt
    have hc : coeff n (j+1) ≠ 0 := by
      unfold coeff
      have e : (j : ℚ) < n := by exact_mod_cast (show j < n by omega)
      push_cast
      exact mul_ne_zero (by positivity) (by linarith)
    apply normalize U (matVec down (unitV p)) _ (U.F_mem 0 rfl _ hp) _ hc
    intro i
    rw [column]
    by_cases e : i.val = j+1
    · simp [down, unitV, p, Fin.ext_iff, e]
    · simp [down, unitV, p, Fin.ext_iff, e]

lemma irreducible (l : Fin 3 → ℤ) (hn : (n : ℤ) = l 0 - l 1) :
    IsIrreducible (rep l hn) := by
  refine ⟨by omega, fun U => ?_⟩
  classical
  by_cases z : ∀ u, U.mem u → ∀ p, u p = 0
  · exact Or.inl z
  push Not at z
  obtain ⟨u,hu,p,hp⟩ := z
  have basis := generate l hn U (firstVec l hn U n u hu ⟨p,hp⟩ (by intro j hj; omega))
  right
  intro v
  have build (s : Finset (Fin (n+1))) : U.mem (fun j => ∑ i ∈ s, v i * unitV i j) := by
    induction s using Finset.induction_on with
    | empty => simpa using U.zero_mem
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact U.add_mem _ _ (U.smul_mem (v i) _ (basis i)) ih
  simpa [unitV] using build Finset.univ

end LeviProof
open LeviProof

theorem OMA.solution : type_of% @OMA.S_mo_372985.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, trivialMod _ _ (by decide)⟩
  · intro d r R
    refine ⟨?_, fun I l h i _ => h i rfl, fun l i hi => by contradiction⟩
    intro i l
    have e : pairZ (simpleRefl R i l) (R.coroot i) = -pairZ l (R.coroot i) := by
      unfold simpleRefl
      simp only [sub_eq_add_neg, ← neg_mul]
      rw [LeviProof.linear, R.diag_two]
      ring
    funext k
    unfold simpleRefl at *
    rw [e]
    ring
  · intro d r m R I V
    refine ⟨dom V, ?_⟩
    rintro hm ⟨rho,hr⟩
    obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ
      (fun j => pairZ (V.wt j) rho) ⟨⟨0,hm⟩, Finset.mem_univ _⟩
    have h : IsHighestWeightVec V (V.wt p) (unitV p) := by
      apply topVec
      intro i hi j
      by_contra ne
      have eq := shift _ _ _ rho (V.E_shift i hi j p ne)
      have le := hp j (Finset.mem_univ _)
      have pos := hr i hi
      omega
    exact ⟨_, _, h, dom V _ _ h⟩
  · intro d r m k R I _ _ hm hk
    exact trivialMod R I (by omega)
  · let l : Fin 3 → ℤ := fun i => if i = 2 then 2 else 1
    refine ⟨l, ?_, ?_⟩
    · intro i hi
      rw [onlyRoot i hi, pairing]
      decide
    · intro h
      have bad := h 1 rfl
      change (0 : ℤ) ≤ -1 at bad
      omega
  · intro l hl
    have h := hl 0 rfl
    rw [pairing] at h
    let n := (l 0 - l 1).toNat
    have hn : (n : ℤ) = l 0 - l 1 := Int.toNat_of_nonneg h
    refine ⟨n+1, rep l hn, by omega, irreducible l hn, unitV 0, ?_⟩
    have e : (rep l hn).wt 0 = l := by funext k; simp [rep]
    have hv := topVec (rep l hn) 0 (by intro i hi j; simp [rep, up])
    rw [e] at hv
    exact hv
