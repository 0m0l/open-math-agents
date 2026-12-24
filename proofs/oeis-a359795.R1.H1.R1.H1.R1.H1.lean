import OMAReductions.R_oeis_a359795_R1_H1_R1_H1_R1

/-!
A collision would determine a unique low support, because at the first
differing index the weighted subset sum changes by an odd multiple of the
corresponding power of two.

The large-index argument constructs that support in three blocks and shows
that it already exceeds the size bound. The remaining indices use finite
kernel-checked certificates.
-/

/-! Prefix uniqueness and a reflected evaluator for weighted subset sums. -/
namespace SparseWeights

open scoped BigOperators
open Finset

def W (b : ℕ) (S : Finset ℕ) : ℕ :=
  ∑ I ∈ S.powerset, b.ascFactorial I.card * ∏ r ∈ I, 2^(r+1)

@[simp] theorem W_empty (b : ℕ) : W b ∅ = 1 := by
  exact DottyCrossSupport.weighted_empty b

theorem W_insert (b i : ℕ) (S : Finset ℕ) (h : i∉S) :
    W b (insert i S) = W b S + b*2^(i+1)*W (b+1) S :=
  DottyCrossSupport.weighted_insert b i S h

theorem W_mod_one (b r : ℕ) (S : Finset ℕ) (h : ∀ i ∈ S, r ≤ i) :
    W b S ≡ 1 [MOD 2^(r+1)] :=
  DottyCrossSupport.weighted_mod_one b r S h

def cut (S : Finset ℕ) (m : ℕ) : Finset ℕ := S.filter (· < m)

theorem project (b m : ℕ) (S : Finset ℕ) :
    W b S ≡ W b (cut S m) [MOD 2^(m+1)] := by
  classical
  induction S using Finset.induction_on generalizing b with
  | empty => simp [cut, Nat.ModEq]
  | @insert r S hr ih =>
    rw [W_insert b r S hr]
    by_cases h : r < m
    · have hr' : r ∉ cut S m := fun h => hr (Finset.mem_filter.mp h).1
      have step : cut (insert r S) m = insert r (cut S m) := by
        ext x
        simp only [cut,Finset.mem_filter,Finset.mem_insert]
        aesop
      rw [step,W_insert b r _ hr']
      exact (ih b).add ((ih (b+1)).mul_left _)
    · have step : cut (insert r S) m = cut S m := by
        ext x
        simp only [cut,Finset.mem_filter,Finset.mem_insert]
        constructor
        · rintro ⟨hx|hx,hm⟩
          · exact (h (hx ▸ hm)).elim
          · exact ⟨hx,hm⟩
        · rintro ⟨hx,hm⟩
          exact ⟨Or.inr hx,hm⟩
      rw [step]
      have d : (2:ℕ)^(m+1) ∣ b*2^(r+1)*W (b+1) S :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _
      simpa using (ih b).add (Nat.modEq_zero_iff_dvd.mpr d)

private theorem insert_not_congr (m : ℕ) (S : Finset ℕ) (h : m∉S) :
    ¬ W 1 (insert m S) ≡ W 1 S [MOD 2^(m+2)] := by
  intro eq
  rw [W_insert 1 m S h,one_mul] at eq
  have h' : (2:ℕ)^(m+1)*W 2 S ≡ 0 [MOD 2^(m+2)] :=
    Nat.ModEq.add_left_cancel' (W 1 S) (by simpa using eq)
  have d := Nat.modEq_zero_iff_dvd.mp h'
  rw [show m+2=m+1+1 by omega,pow_succ] at d
  have even := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<(2:ℕ)^(m+1)) d
  have odd := W_mod_one 2 0 S (fun _ _ => Nat.zero_le _)
  change W 2 S%2=1%2 at odd
  have z := Nat.mod_eq_zero_of_dvd even
  omega

/-- Binary reductions of the weighted value determine its low support. -/
theorem prefix_unique (m : ℕ) (S T : Finset ℕ)
    (hS : ∀ k∈S,k < m) (hT : ∀ k∈T,k < m)
    (eq : W 1 S ≡ W 1 T [MOD 2^(m+1)]) : S=T := by
  classical
  induction m generalizing S T with
  | zero =>
    ext x
    exact ⟨fun h => (Nat.not_lt_zero _ (hS _ h)).elim,
      fun h => (Nat.not_lt_zero _ (hT _ h)).elim⟩
  | succ m ih =>
    have cs : cut S m = S.erase m := by
      ext k
      simp only [cut,Finset.mem_filter,Finset.mem_erase]
      constructor
      · intro h; exact ⟨by omega,h.1⟩
      · intro h; have := hS _ h.2; exact ⟨h.2,by omega⟩
    have ct : cut T m = T.erase m := by
      ext k
      simp only [cut,Finset.mem_filter,Finset.mem_erase]
      constructor
      · intro h; exact ⟨by omega,h.1⟩
      · intro h; have := hT _ h.2; exact ⟨h.2,by omega⟩
    have low := (project 1 m S).symm.trans <|
      (eq.of_dvd (pow_dvd_pow _ (by omega))).trans (project 1 m T)
    have same := ih (cut S m) (cut T m) (fun _ h => (Finset.mem_filter.mp h).2)
      (fun _ h => (Finset.mem_filter.mp h).2) low
    rw [cs,ct] at same
    by_cases a : m ∈ S <;> by_cases b : m ∈ T
    · rw [← insert_erase a, ← insert_erase b, same]
    · rw [← insert_erase a, same, Finset.erase_eq_of_notMem b] at eq
      exact (insert_not_congr m T b eq).elim
    · rw [← insert_erase b, ← same, Finset.erase_eq_of_notMem a] at eq
      exact (insert_not_congr m S a eq.symm).elim
    · rwa [Finset.erase_eq_of_notMem a,Finset.erase_eq_of_notMem b] at same

theorem equal_cuts (S T : Finset ℕ) (m : ℕ)
    (eq : W 1 S ≡ W 1 T [MOD 2^(m+1)]) : cut S m=cut T m := by
  exact prefix_unique m _ _ (fun _ h => (Finset.mem_filter.mp h).2)
    (fun _ h => (Finset.mem_filter.mp h).2)
    ((project 1 m S).symm.trans (eq.trans (project 1 m T)))

/-- Store evaluations at all consecutive parameters through the requested
limit. A new weight uses two consecutive entries from the previous row. -/
def levels : List ℕ → ℕ → List ℕ
  | [], limit => List.replicate (limit+1) 1
  | x::xs, limit =>
    let row := levels xs (limit+1)
    (List.range (limit+1)).map fun b =>
      row[b]?.getD 0 + b*2^(x+1)*row[b+1]?.getD 0

theorem levels_correct (xs : List ℕ) (hn : xs.Nodup)
    (limit b : ℕ) (hb : b ≤ limit) :
    (levels xs limit)[b]?.getD 0 = W b xs.toFinset := by
  induction xs generalizing limit b with
  | nil =>
    simp [levels,show b<limit+1 by omega]
  | cons x xs ih =>
    have fresh : x ∉ xs.toFinset :=
      fun h => (List.nodup_cons.mp hn).1 (List.mem_toFinset.mp h)
    have hnd := (List.nodup_cons.mp hn).2
    simp [levels,show b<limit+1 by omega,W_insert _ _ _ fresh,
      ih hnd (limit+1) b (by omega),ih hnd (limit+1) (b+1) (by omega : b+1≤limit+1)]

def eval (xs : List ℕ) : ℕ := (levels xs 1)[1]?.getD 0

theorem eval_correct (xs : List ℕ) (h : xs.Nodup) : eval xs = W 1 xs.toFinset :=
  levels_correct xs h 1 1 (by decide)


end SparseWeights

/-! Size and exact-value certificates from certified low binary support. -/
namespace SparseWeights

open Finset

def constant (i : ℕ) : ℕ := 1+3*2^(i+1)

def target (i j : ℕ) : ℕ :=
  1+3*2^(i+1)+3*2^(j+1)+12*(2^(i+1)*2^(j+1))

theorem target_mod (i j m : ℕ) (hj : m ≤ j) :
    target i j ≡ constant i [MOD 2^(m+1)] := by
  have eq : target i j = constant i+(3+12*2^(i+1))*2^(j+1) := by
    unfold target constant
    ring
  rw [eq]
  have d : (2:ℕ)^(m+1) ∣ (3+12*2^(i+1))*2^(j+1) :=
    dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  simpa only [Nat.add_zero] using (Nat.ModEq.refl (constant i)).add (Nat.modEq_zero_iff_dvd.mpr d)

theorem many_forced (S : Finset ℕ) (i j m : ℕ) (P : List ℕ)
    (hj : m ≤ j) (hnd : P.Nodup)
    (hlt : P.all (fun r => decide (r < m)) = true)
    (hbits : eval P ≡ constant i [MOD 2^(m+1)])
    (hcard : 2*i+10 < P.length) (hs : S.card ≤ 2*i+10) :
    W 1 S ≠ target i j := by
  intro eq
  have hc := (target_mod i j m hj).trans hbits.symm
  rw [← eq,eval_correct P hnd] at hc
  have e := equal_cuts S P.toFinset m hc
  have allBelow : ∀ r∈P.toFinset, r < m := by
    intro r hr
    exact of_decide_eq_true (List.all_eq_true.mp hlt r (List.mem_toFinset.mp hr))
  have hCut : cut P.toFinset m = P.toFinset := Finset.filter_true_of_mem allBelow
  rw [hCut] at e
  have lo : P.toFinset.card ≤ S.card :=
    e ▸ Finset.card_le_card (Finset.filter_subset _ _)
  rw [List.toFinset_card_of_nodup hnd] at lo
  omega

theorem short_case (S : Finset ℕ) (i j : ℕ) (P : List ℕ)
    (hs : ∀ r∈S, r < j) (hnd : P.Nodup)
    (hlt : P.all (fun r => decide (r < j)) = true)
    (hbits : eval P ≡ constant i [MOD 2^(j+1)])
    (hne : eval P ≠ target i j) :
    W 1 S ≠ target i j := by
  intro eq
  have hc := (target_mod i j j le_rfl).trans hbits.symm
  rw [← eq,eval_correct P hnd] at hc
  have e := prefix_unique j S P.toFinset hs
    (fun r hr => of_decide_eq_true (List.all_eq_true.mp hlt r (List.mem_toFinset.mp hr))) hc
  exact hne ((eval_correct P hnd).trans (e ▸ eq))

end SparseWeights

/-! Kernel certificates for the sparse branch when the early index is below fifteen. -/
namespace SparseWeights

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in

theorem finite_sparse (S : Finset ℕ) (i j : ℕ) (hi : i ≤ 14)
    (hs : S.card ≤ 2*i+10) (hsep : 3*i+4 < j)
    (hfar : 2*(i+1)^2+5*(i+1) < j+2) (below : ∀ r∈S,r < j) :
    W 1 S ≠ target i j := by
  interval_cases i
  · by_cases hc : 21 ≤ j
    · exact many_forced S 0 j 21 [0, 1, 3, 4, 6, 8, 13, 14, 18, 19, 20] hc
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) hs
    · norm_num at hsep hfar
      have low : 6 ≤ j := by omega
      interval_cases j
      · exact short_case S 0 6 [0, 1, 3, 4] below
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact short_case S 0 7 [0, 1, 3, 4, 6] below
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact short_case S 0 8 [0, 1, 3, 4, 6] below
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact short_case S 0 9 [0, 1, 3, 4, 6, 8] below
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact short_case S 0 10 [0, 1, 3, 4, 6, 8] below
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact short_case S 0 11 [0, 1, 3, 4, 6, 8] below
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact short_case S 0 12 [0, 1, 3, 4, 6, 8] below
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact short_case S 0 13 [0, 1, 3, 4, 6, 8] below
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact short_case S 0 14 [0, 1, 3, 4, 6, 8, 13] below
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact short_case S 0 15 [0, 1, 3, 4, 6, 8, 13, 14] below
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact short_case S 0 16 [0, 1, 3, 4, 6, 8, 13, 14] below
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact short_case S 0 17 [0, 1, 3, 4, 6, 8, 13, 14] below
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact short_case S 0 18 [0, 1, 3, 4, 6, 8, 13, 14] below
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact short_case S 0 19 [0, 1, 3, 4, 6, 8, 13, 14, 18] below
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact short_case S 0 20 [0, 1, 3, 4, 6, 8, 13, 14, 18, 19] below
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · by_cases hc : 23 ≤ j
    · exact many_forced S 1 j 23 [1, 2, 5, 6, 7, 9, 12, 13, 15, 16, 18, 20, 22] hc
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) hs
    · norm_num at hsep hfar
      have low : 17 ≤ j := by omega
      interval_cases j
      · exact short_case S 1 17 [1, 2, 5, 6, 7, 9, 12, 13, 15, 16] below
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact short_case S 1 18 [1, 2, 5, 6, 7, 9, 12, 13, 15, 16] below
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact short_case S 1 19 [1, 2, 5, 6, 7, 9, 12, 13, 15, 16, 18] below
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact short_case S 1 20 [1, 2, 5, 6, 7, 9, 12, 13, 15, 16, 18] below
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact short_case S 1 21 [1, 2, 5, 6, 7, 9, 12, 13, 15, 16, 18, 20] below
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact short_case S 1 22 [1, 2, 5, 6, 7, 9, 12, 13, 15, 16, 18, 20] below
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact many_forced S 2 j 32 [2, 3, 7, 8, 9, 10, 12, 16, 17, 18, 19, 24, 26, 29, 31]
      (by norm_num at hfar; omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hs
  · exact many_forced S 3 j 33 [3, 4, 9, 10, 11, 12, 13, 15, 20, 21, 22, 24, 25, 26, 28, 29, 32]
      (by norm_num at hfar; omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hs
  · exact many_forced S 4 j 46 [4, 5, 11, 12, 13, 14, 15, 16, 18, 24, 25, 26, 30, 34, 35, 38, 43, 44, 45]
      (by norm_num at hfar; omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hs
  · exact many_forced S 5 j 45 [5, 6, 13, 14, 15, 16, 17, 18, 19, 21, 28, 29, 30, 33, 34, 35, 36, 38, 39, 41, 44]
      (by norm_num at hfar; omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hs
  · exact many_forced S 6 j 61 [6, 7, 15, 16, 17, 18, 19, 20, 21, 22, 24, 32, 33, 34, 37, 40, 44, 45, 47, 50, 56, 58, 60]
      (by norm_num at hfar; omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hs
  · exact many_forced S 7 j 57 [7, 8, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 36, 37, 38, 41, 43, 44, 45, 46, 48, 49, 51, 53, 56]
      (by norm_num at hfar; omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hs
  · exact many_forced S 8 j 72 [8, 9, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 40, 41, 42, 45, 47, 50, 54, 55, 57, 59, 62, 68, 69, 71]
      (by norm_num at hfar; omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hs
  · exact many_forced S 9 j 69 [9, 10, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 44, 45, 46, 49, 51, 53, 54, 55, 56, 58, 59, 61, 63, 65, 68]
      (by norm_num at hfar; omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hs
  · exact many_forced S 10 j 86 [10, 11, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 48, 49, 50, 53, 55, 57, 60, 64, 65, 67, 69, 71, 74, 80, 81, 85]
      (by norm_num at hfar; omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hs
  · exact many_forced S 11 j 81 [11, 12, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 52, 53, 54, 57, 59, 61, 63, 64, 65, 66, 68, 69, 71, 73, 75, 77, 80]
      (by norm_num at hfar; omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hs
  · exact many_forced S 12 j 99 [12, 13, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 56, 57, 58, 61, 63, 65, 67, 70, 74, 75, 77, 79, 81, 83, 86, 92, 93, 98]
      (by norm_num at hfar; omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hs
  · exact many_forced S 13 j 93 [13, 14, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 60, 61, 62, 65, 67, 69, 71, 73, 74, 75, 76, 78, 79, 81, 83, 85, 87, 89, 92]
      (by norm_num at hfar; omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hs
  · exact many_forced S 14 j 111 [14, 15, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 64, 65, 66, 69, 71, 73, 75, 77, 80, 84, 85, 87, 89, 91, 93, 95, 98, 104, 105, 110]
      (by norm_num at hfar; omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hs


end SparseWeights

/-! Third-order modular expansion of weighted sums. The factor six keeps
the identities integral without choosing inverses in a dyadic ring. -/
namespace SparseWeights

open Finset
open scoped BigOperators

def jet {A : Type*} [CommRing A] (u b x y z v0 v1 v2 v3 : A) : A :=
  6*v0 + 6*b*u*v1*x + 3*b*(b+1)*u^2*v2*(x^2-y) +
    b*(b+1)*(b+2)*u^3*v3*(x^3-3*x*y+2*z)

theorem jet_step {A : Type*} [CommRing A] (u b x y z t v0 v1 v2 v3 v4 : A) :
    jet u b (x+t) (y+t^2) (z+t^3) v0 v1 v2 v3 =
      jet u b x y z v0 v1 v2 v3 +
        b*u*t*jet u (b+1) x y z v1 v2 v3 v4 -
        u^4*(b*(b+1)*(b+2)*(b+3)*t*v4*(x^3-3*x*y+2*z)) := by
  unfold jet
  ring

theorem modular_cubic (P R : Finset ℕ) (u : ℕ) (v : ℕ → ℕ)
    (hdis : Disjoint P R) (hscale : ∀ r∈R, (2:ℕ)^(r+1)=u*v r) (b : ℕ) :
    let A := ZMod (u^4)
    let m := fun k : ℕ => ∑ r∈R, ((v r : ℕ) : A)^k
    let w := fun k : ℕ => (W k P : A)
    (6 : A)*(W b (P∪R) : A) =
      jet (u : A) b (m 1) (m 2) (m 3) (w b) (w (b+1)) (w (b+2)) (w (b+3)) := by
  classical
  let A := ZMod (u^4)
  have hh : (u : A)^4 = 0 := by rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  induction R using Finset.induction_on generalizing b with
  | empty => simp [jet]
  | @insert r R hr ih =>
    have dis : Disjoint P R := hdis.mono_right (Finset.subset_insert _ _)
    have sc : ∀ k ∈ R, (2:ℕ)^(k+1)=u*v k :=
      fun k hk => hscale k (Finset.mem_insert_of_mem hk)
    have hnot : r ∉ P∪R := by
      have np : r∉P := fun h => Finset.disjoint_left.mp hdis h
        (Finset.mem_insert_self _ _)
      simp [np,hr]
    have merge : P∪insert r R = insert r (P∪R) := by ext; simp
    let x : A := ∑ z∈R, (v z : A)
    let y : A := ∑ z∈R, (v z : A)^2
    let z : A := ∑ z∈R, (v z : A)^3
    let t : A := v r
    let w := fun k : ℕ => (W k P : A)
    have h1 : (6 : A)*(W b (P∪R) : A) =
        jet (u : A) b x y z (w b) (w (b+1)) (w (b+2)) (w (b+3)) := by
      simpa [x,y,z,w] using ih dis sc b
    have h2 : (6 : A)*(W (b+1) (P∪R) : A) =
        jet (u : A) ((b : A)+1) x y z (w (b+1)) (w (b+2)) (w (b+3)) (w (b+4)) := by
      simpa [x,y,z,w,Nat.add_assoc] using ih dis sc (b+1)
    have scale : ((2 : A)^(r+1)) = (u : A)*t := by
      calc
        _ = ((2^(r+1) : ℕ) : A) := (Nat.cast_pow 2 _).symm
        _ = ((u*v r : ℕ) : A) := congrArg (fun x : ℕ => (x : A))
          (hscale r (Finset.mem_insert_self _ _))
        _ = _ := Nat.cast_mul u (v r)
    change (6 : A)*(W b (P∪insert r R) : A) =
      jet (u : A) b (∑ k∈insert r R,(v k : A)^1) (∑ k∈insert r R,(v k : A)^2)
        (∑ k∈insert r R,(v k : A)^3) (w b) (w (b+1)) (w (b+2)) (w (b+3))
    simp only [Finset.sum_insert hr,pow_one]
    change (6 : A)*(W b (P∪insert r R) : A) =
        jet (u : A) b (t+x) (t^2+y) (t^3+z) (w b) (w (b+1)) (w (b+2)) (w (b+3))
    calc
      _ = (6 : A)*(W b (P∪R) : A) + (b : A)*(u : A)*t*(6*(W (b+1) (P∪R) : A)) := by
        rw [merge,W_insert b r _ hnot, Nat.cast_add]
        have hscale' : ((2^(r+1) : ℕ) : A) = (u : A)*t :=
          (Nat.cast_pow 2 _).trans scale
        have factor : ((b*2^(r+1)*W (b+1) (P∪R) : ℕ) : A) =
            (b : A)*(u : A)*t*(W (b+1) (P∪R) : A) := by
          calc
            _ = ((b*2^(r+1) : ℕ) : A)*(W (b+1) (P∪R) : A) := Nat.cast_mul _ _
            _ = (b : A)*((2^(r+1) : ℕ) : A)*(W (b+1) (P∪R) : A) := by
              rw [Nat.cast_mul]
            _ = _ := by rw [hscale']; ring
        rw [factor]
        ring
      _ = _ := by
        rw [h1,h2,add_comm t x,add_comm (t^2) y,add_comm (t^3) z,jet_step,hh,zero_mul,sub_zero]


end SparseWeights

/-! Cleared-denominator identities for the second and third forced blocks. -/
namespace SparseWeights

theorem first_block_polynomial (w : ℤ) :
    1+(1+6*w+12*w^2)*(6*w-1)=4*w^2*(6+18*w) := by ring

theorem second_block_polynomial (w : ℤ) :
    3*(6+18*w)+(1+6*w+12*w^2)*(4*w^2+78*w-22)+
      2*(1+9*w+24*w^2)*(28*w^2-18*w+2) =
      3*(4*w^2)*(116*w^2+50*w+3) := by ring

/-- The low sixteen bits in the third block solve the cleared
third-moment equation. -/
theorem low_third (w b y z : ℤ) (hw : (65536:ℤ) ∣ w)
    (hb : 3*b=4*w^2+78*w-22) (hy : 3*y=52*w^2-1)
    (hz : 7*z=456*w^3-1) :
    (65536:ℤ) ∣ (116*w^2+50*w+3)+(1+6*w+12*w^2)*34313+
      2*(1+9*w+24*w^2)*(6*w-1)*b+
      (1+12*w+40*w^2)*((6*w-1)^3-3*(6*w-1)*y+2*z) := by
  let A := ZMod 65536
  have wzero : (w : A)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd w 65536).mpr hw
  have hb' : (3 : A)*(b : A) = -22 := by
    have e := congrArg (fun t : ℤ => (t:ZMod 65536)) hb
    simp only [Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_ofNat] at e
    change (w : ZMod 65536)=0 at wzero
    simpa [wzero] using e
  have hy' : (3 : A)*(y : A) = -1 := by
    have e := congrArg (fun t : ℤ => (t:ZMod 65536)) hy
    simp only [Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_ofNat] at e
    change (w : ZMod 65536)=0 at wzero
    simpa [wzero] using e
  have hz' : (7 : A)*(z : A) = -1 := by
    have e := congrArg (fun t : ℤ => (t:ZMod 65536)) hz
    simp only [Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_ofNat] at e
    change (w : ZMod 65536)=0 at wzero
    simpa [wzero] using e
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have hunit : IsUnit (21 : A) := (ZMod.isUnit_iff_coprime 21 65536).mpr (by decide)
  apply hunit.mul_right_cancel
  push_cast
  simp only [wzero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,add_zero,one_mul,
    zero_sub,mul_one,mul_neg]
  calc
    _ = (720896 : A) := by linear_combination -14*hb'+21*hy'+6*hz'
    _ = _ := by decide


/-- The constant-through-cubic contribution of the three candidate blocks
vanishes at the requested truncation. The high moments r and t are arbitrary. -/
theorem candidate_residue (w b y z r t : ℤ) (hw : (65536 : ℤ) ∣ w)
    (hb : 3*b=4*w^2+78*w-22) (hy : 3*y=52*w^2-1)
    (hz : 7*z=456*w^3-1) :
    let u := 4*w^2
    let x := 6*w-1
    let X := x+u*b+u^2*34313
    let Y := y+u^2*r
    let Z := z+u^3*t
    u^3*65536 ∣ u+(1+6*w+12*w^2)*u*X+
      (1+9*w+24*w^2)*u^2*(X^2-Y)+(1+12*w+40*w^2)*u^3*(X^3-3*X*Y+2*Z) := by
  dsimp only
  let u := 4*w^2
  let a := 1+6*w+12*w^2
  let d := 1+9*w+24*w^2
  let e := 1+12*w+40*w^2
  let x := 6*w-1
  let k := 116*w^2+50*w+3
  let L := b+u*34313
  let R := d*(2*x*34313+L^2-r)+e*(3*x^2*L+3*x*u*L^2+u^2*L^3-
    3*L*y-3*(x+u*L)*u*r+2*u^2*t)
  have hlin : 6+18*w+a*b+d*(x^2-y)=u*k := by
    apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
    dsimp [a,d,x,u,k]
    linear_combination (1+6*w+12*w^2)*hb-(1+9*w+24*w^2)*hy+second_block_polynomial w
  have eq : u+a*u*(x+u*b+u^2*34313)+d*u^2*((x+u*b+u^2*34313)^2-(y+u^2*r))+
      e*u^3*((x+u*b+u^2*34313)^3-3*(x+u*b+u^2*34313)*(y+u^2*r)+2*(z+u^3*t)) =
      u^3*(k+a*34313+2*d*x*b+e*(x^3-3*x*y+2*z))+u^4*R := by
    dsimp [R,L,x,u,a,d,e,k] at *
    linear_combination (4*w^2)*first_block_polynomial w+(4*w^2)^2*hlin
  change u^3*65536 ∣ _
  rw [eq]
  apply dvd_add
  · exact Int.mul_dvd_mul_left _ (low_third w b y z hw hb hy hz)
  · have hu : (65536 : ℤ) ∣ u := by
      dsimp [u]
      exact dvd_mul_of_dvd_right (dvd_pow hw (by decide : 2 ≠ 0)) 4
    rw [show u^4*R=u^3*(u*R) by ring]
    exact Int.mul_dvd_mul_left _ (dvd_mul_of_dvd_left hu _)


end SparseWeights

/-! Verification of the three-block candidate from exact moment data. -/
namespace SparseWeights

open Finset
open scoped BigOperators

private theorem map_jet {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (u b x y z v0 v1 v2 v3 : A) :
    f (jet u b x y z v0 v1 v2 v3) =
      jet (f u) (f b) (f x) (f y) (f z) (f v0) (f v1) (f v2) (f v3) := by
  simp only [jet,map_add,map_mul,map_sub,map_pow,map_ofNat,map_one]

private theorem cancel_to_pow (m M x y : ℕ) (v : ℤ)
    (dvdM : 2*2^m ∣ M) (hv : (2:ℤ)^m ∣ v)
    (he : (6 : ZMod M)*(x : ZMod M) = 6*(y : ZMod M)+6*(v : ZMod M)) :
    x ≡ y [MOD 2^m] := by
  let q := 2*2^m
  let f : ZMod M →+* ZMod q := ZMod.castHom dvdM (ZMod q)
  have zeroZ : ((6*v : ℤ) : ZMod q)=0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    obtain ⟨r,hr⟩ := hv
    refine ⟨3*r,?_⟩
    dsimp [q]
    rw [hr]
    ring
  have eq := congrArg f he
  simp only [map_mul,map_add,map_ofNat,map_natCast,map_intCast] at eq
  have zz : (6 : ZMod q)*(v:ZMod q)=0 := by
    simpa only [Int.cast_mul,Int.cast_ofNat] using zeroZ
  rw [zz,add_zero] at eq
  have mod : 6*x ≡ 6*y [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using eq)
  have hq : 0 < q := by dsimp [q]; positivity
  have hg : Nat.gcd q 6=2 := by
    change Nat.gcd (2*2^m) (2*3)=2
    rw [Nat.gcd_mul_left,(Nat.Coprime.pow_left _ (by decide : Nat.Coprime 2 3)).gcd_eq_one,
      Nat.mul_one]
  have e := Nat.ModEq.cancel_left_div_gcd hq mod
  rw [hg] at e
  simpa only [q,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e

set_option maxHeartbeats 3000000 in
theorem candidate_congr (a : ℕ) (ha : 16 ≤ a) (P R : Finset ℕ)
    (v : ℕ → ℕ) (b y z r t : ℤ)
    (dis : Disjoint P R)
    (scale : ∀ k∈R, (2:ℕ)^(k+1)=2^(2*a+2)*v k)
    (p1 : W 1 P = 1+3*2^a+2^(2*a+2))
    (p2 : W 2 P = 1+6*2^a+12*(2^a)^2)
    (p3 : W 3 P = 1+9*2^a+24*(2^a)^2)
    (p4 : W 4 P = 1+12*2^a+40*(2^a)^2)
    (hb : 3*b=4*(2:ℤ)^(2*a)+78*2^a-22)
    (hy : 3*y=52*(2:ℤ)^(2*a)-1)
    (hz : 7*z=456*(2:ℤ)^(3*a)-1)
    (hx : (∑ k∈R,(v k : ℤ)) =
      6*(2:ℤ)^a-1+2^(2*a+2)*b+(2^(2*a+2))^2*34313)
    (hY : (∑ k∈R,(v k : ℤ)^2) = y+(2^(2*a+2))^2*r)
    (hZ : (∑ k∈R,(v k : ℤ)^3) = z+(2^(2*a+2))^3*t) :
    W 1 (P∪R) ≡ 1+3*2^a [MOD 2^(6*a+22)] := by
  let w : ℤ := 2^a
  let u : ℕ := 2^(2*a+2)
  let M : ℕ := 2^(6*a+22)
  let C : ℕ := 1+3*2^a
  let X : ℤ := ∑ k∈R,(v k : ℤ)
  let Y : ℤ := ∑ k∈R,(v k : ℤ)^2
  let Z : ℤ := ∑ k∈R,(v k : ℤ)^3
  let res : ℤ := u+(1+6*w+12*w^2)*u*X+(1+9*w+24*w^2)*u^2*(X^2-Y)+
      (1+12*w+40*w^2)*u^3*(X^3-3*X*Y+2*Z)
  have ue : (u : ℤ)=4*w^2 := by
    dsimp [u,w]
    rw [show 2*a+2=a*2+2 by omega,pow_add,pow_mul]
    ring
  have hM : (M : ℤ)=(u : ℤ)^3*65536 := by
    dsimp [M,u]
    rw [show (65536:ℤ)=2^16 by decide,
      ← pow_mul,← pow_add]
    congr 1
    omega
  have wd : (65536 : ℤ)∣w := by
    dsimp [w]
    rw [show (65536:ℤ)=2^16 by decide]
    exact pow_dvd_pow _ ha
  have hb' : 3*b=4*w^2+78*w-22 := by
    simpa only [w,← pow_mul,Nat.mul_comm a 2] using hb
  have hy' : 3*y=52*w^2-1 := by
    simpa only [w,← pow_mul,Nat.mul_comm a 2] using hy
  have hz' : 7*z=456*w^3-1 := by
    simpa only [w,← pow_mul,Nat.mul_comm a 3] using hz
  have hX : X=6*w-1+4*w^2*b+(4*w^2)^2*34313 := by
    dsimp [X]
    rw [hx]
    have cast_u : (2:ℤ)^(2*a+2) = 4*w^2 := by
      simpa only [u,Nat.cast_pow,Nat.cast_ofNat] using ue
    rw [cast_u]
  have hYY : Y=y+(4*w^2)^2*r := by
    dsimp [Y]
    rw [hY]
    have cast_u : (2:ℤ)^(2*a+2) = 4*w^2 := by
      simpa only [u,Nat.cast_pow,Nat.cast_ofNat] using ue
    rw [cast_u]
  have hZZ : Z=z+(4*w^2)^3*t := by
    dsimp [Z]
    rw [hZ]
    have cast_u : (2:ℤ)^(2*a+2) = 4*w^2 := by
      simpa only [u,Nat.cast_pow,Nat.cast_ofNat] using ue
    rw [cast_u]
  have resDiv : (M : ℤ) ∣ res := by
    dsimp [res]
    rw [hM,ue,hX,hYY,hZZ]
    exact candidate_residue w b y z r t wd hb' hy' hz'
  let A := ZMod (u^4)
  have jr := modular_cubic P R u v dis scale 1
  have hcast : (6:A)*(W 1 (P∪R) : A) = 6*(C:A)+6*(res:A) := by
    simp only [Nat.cast_one,Nat.reduceAdd] at jr
    rw [jr]
    have hIntegral : jet (u:ℤ) 1 X Y Z (W 1 P) (W 2 P) (W 3 P) (W 4 P) =
        6*(C:ℤ)+6*res := by
      rw [p1,p2,p3,p4]
      dsimp [jet,res,C]
      have uI : (u:ℤ)=(2:ℤ)^(2*a+2) := Nat.cast_pow 2 _
      rw [uI]
      simp only [w]
      ring
    have mapped := congrArg (Int.castRingHom A) hIntegral
    simp only [map_jet,map_add,map_mul] at mapped
    change jet (↑(u:ℤ):A) (↑(1:ℤ):A) (X:A) (Y:A) (Z:A)
      (↑(W 1 P:ℤ):A) (↑(W 2 P:ℤ):A) (↑(W 3 P:ℤ):A) (↑(W 4 P:ℤ):A) =
        (↑(6:ℤ):A)*(↑(C:ℤ):A)+(↑(6:ℤ):A)*(res:A) at mapped
    have hX' : (X:A) = ∑ k∈R,(v k:A)^1 := by
      change (Int.castRingHom A) (∑ k∈R,(v k:ℤ)) = _
      simp only [map_sum,map_natCast,pow_one]
    have hY' : (Y:A) = ∑ k∈R,(v k:A)^2 := by
      change (Int.castRingHom A) (∑ k∈R,(v k:ℤ)^2) = _
      simp only [map_sum,map_natCast,map_pow]
    have hZ' : (Z:A) = ∑ k∈R,(v k:A)^3 := by
      change (Int.castRingHom A) (∑ k∈R,(v k:ℤ)^3) = _
      simp only [map_sum,map_natCast,map_pow]
    simpa only [hX',hY',hZ',Int.cast_natCast,Int.cast_ofNat,Int.cast_one] using mapped
  have pl : (u^4 : ℕ) = 2^(8*a+8) := by
    dsimp [u]
    rw [← pow_mul]
    congr 1
    omega
  have le : 6*a+22+1 ≤ 8*a+8 := by omega
  have du : (2*M : ℕ) ∣ u^4 := by
    rw [pl,show 2*M=(2:ℕ)^(6*a+22+1) by
      calc 2*M = M*2 := by ring
           _ = _ := (pow_succ (2:ℕ) (6*a+22)).symm]
    exact pow_dvd_pow _ le
  have hd : (2:ℤ)^(6*a+22) ∣ res := by simpa only [M,Nat.cast_pow,Nat.cast_ofNat] using resDiv
  exact cancel_to_pow (6*a+22) (u^4) _ C res du hd hcast


end SparseWeights

/-! The middle block of the explicit sparse-support contradiction. -/
namespace SparseWeights

open Finset
open scoped BigOperators

def bitsum (S : Finset ℕ) : ℤ := ∑ e∈S,(2:ℤ)^e

def shift (a : ℕ) (S : Finset ℕ) := S.image (a+·)

theorem shift_card (a : ℕ) (S : Finset ℕ) : (shift a S).card=S.card :=
  Finset.card_image_of_injective S (by intro x y h; exact Nat.add_left_cancel h)

theorem shift_sum (a : ℕ) (S : Finset ℕ) : bitsum (shift a S) = (2:ℤ)^a*bitsum S := by
  unfold bitsum shift
  rw [Finset.sum_image (fun x _ y _ h => by omega),Finset.mul_sum]
  exact Finset.sum_congr rfl (fun e _ => pow_add _ _ _)

private def evenBits (a : ℕ) : Finset ℕ := (Finset.range (a+1)).image (2*·)
private def O0 : Finset ℕ := {0,2,4}
private def L0 : Finset ℕ := {1,2,3}
private def base (a : ℕ) : Finset ℕ := (evenBits a \ O0)∪L0

private theorem mem_evenBits {a e : ℕ} :
    e∈evenBits a ↔ e≤2*a ∧ Even e := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    have := Finset.mem_range.mp hx
    exact ⟨by omega,even_two_mul _⟩
  · rintro ⟨hb,x,hx⟩
    apply Finset.mem_image.mpr
    exact ⟨x,Finset.mem_range.mpr (by omega),by omega⟩

private theorem old_subset (a : ℕ) (ha : 16 ≤ a) : O0 ⊆ evenBits a := by
  intro e he
  simp only [O0,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> exact mem_evenBits.mpr ⟨by omega,by decide⟩

private theorem base_dis (a : ℕ) : Disjoint (evenBits a \ O0) L0 := by
  apply Finset.disjoint_left.mpr
  intro e h g
  have he := (mem_evenBits.mp (Finset.mem_sdiff.mp h).1).2
  simp only [L0,Finset.mem_insert,Finset.mem_singleton] at g
  rcases g with rfl | rfl | rfl
  · exact (show ¬Even (1:ℕ) by decide) he
  · exact (Finset.mem_sdiff.mp h).2 (by decide)
  · exact (show ¬Even (3:ℕ) by decide) he

private theorem base_card (a : ℕ) (ha : 16 ≤ a) : (base a).card=a+1 := by
  rw [base,Finset.card_union_of_disjoint (base_dis a),Finset.card_sdiff_of_subset (old_subset a ha)]
  have e : (evenBits a).card=a+1 := by
    rw [evenBits,Finset.card_image_of_injective _ (by intro x y h; change 2*x=2*y at h; omega),Finset.card_range]
  have ho : O0.card=3 := by decide
  have hn : L0.card=3 := by decide
  omega

theorem geomZ (b : ℤ) (a : ℕ) :
    (b-1)*(∑ k∈Finset.range (a+1),b^k)=b^(a+1)-1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ,mul_add,ih,pow_succ]
    ring

private theorem even_sum (a : ℕ) : 3*bitsum (evenBits a)=4*(2:ℤ)^(2*a)-1 := by
  unfold bitsum evenBits
  rw [Finset.sum_image (fun x _ y _ h => by omega)]
  have h : (∑ k∈Finset.range (a+1),(2:ℤ)^(2*k)) =
      ∑ k∈Finset.range (a+1),(4:ℤ)^k := by
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_mul,show (2:ℤ)^2=4 by decide]
  rw [h]
  have equal : (4:ℤ)^a=(2:ℤ)^(2*a) := by rw [pow_mul]; norm_num
  have hg := geomZ 4 a
  rw [pow_succ (4:ℤ) a,equal,mul_comm ((2:ℤ)^(2*a)) 4] at hg
  simpa using hg

private theorem base_sum (a : ℕ) (ha : 16 ≤ a) :
    3*bitsum (base a)=4*(2:ℤ)^(2*a)-22 := by
  have r := Finset.sum_sdiff (f:=fun k => (2:ℤ)^k) (old_subset a ha)
  change bitsum (evenBits a \ O0)+bitsum O0=bitsum (evenBits a) at r
  have b : bitsum (base a)=bitsum (evenBits a \ O0)+bitsum L0 :=
    Finset.sum_union (base_dis a)
  have h0 : bitsum O0=21 := by decide +kernel
  have h1 : bitsum L0=14 := by decide +kernel
  linarith [even_sum a]

private theorem replace_bits (a : ℕ) (ha : 16 ≤ a) (O L : Finset ℕ)
    (smallO : ∀ x∈O,x≤6) (smallL : ∀ x∈L,x≤6)
    (parO : ∀ x∈O,x%2=a%2)
    (noDup : ∀ x∈L,x%2=a%2 → x∈O)
    (counts : O.card≤L.card+1) (sums : bitsum L=bitsum O+26) :
    ∃ E : Finset ℕ, a≤E.card ∧ (∀ e∈E,e≤2*a) ∧
      3*bitsum E=4*(2:ℤ)^(2*a)+78*2^a-22 := by
  have hOld : shift a O ⊆ base a := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    have h1 := smallO x hx
    have h2 := parO x hx
    have ev : Even (a+x) := Nat.even_iff.mpr (by omega)
    have hmem : a+x ∈ evenBits a := mem_evenBits.mpr ⟨by omega,ev⟩
    have hn : a+x∉O0 := by simp [O0]; omega
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hmem,hn⟩)
  have dis : Disjoint (base a \ shift a O) (shift a L) := by
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he'
    obtain ⟨hy,hn⟩ := Finset.mem_sdiff.mp he
    rcases Finset.mem_union.mp hy with h | h
    · have ev := (mem_evenBits.mp (Finset.mem_sdiff.mp h).1).2
      have eq := Nat.even_iff.mp ev
      exact hn (Finset.mem_image.mpr ⟨x,noDup x hx (by omega),rfl⟩)
    · simp only [L0,Finset.mem_insert,Finset.mem_singleton] at h
      omega
  let E := (base a \ shift a O)∪shift a L
  refine ⟨E,?_,?_,?_⟩
  · dsimp [E]
    rw [Finset.card_union_of_disjoint dis,Finset.card_sdiff_of_subset hOld,
      base_card a ha,shift_card,shift_card]
    omega
  · intro e he
    rcases Finset.mem_union.mp he with h | h
    · rcases Finset.mem_union.mp (Finset.mem_sdiff.mp h).1 with h | h
      · exact (mem_evenBits.mp (Finset.mem_sdiff.mp h).1).1
      · simp only [L0,Finset.mem_insert,Finset.mem_singleton] at h
        omega
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      have := smallL x hx
      omega
  · have r := Finset.sum_sdiff (f:=fun k => (2:ℤ)^k) hOld
    change bitsum (base a \ shift a O)+bitsum (shift a O)=bitsum (base a) at r
    have eq : bitsum E=bitsum (base a \ shift a O)+bitsum (shift a L) :=
      Finset.sum_union dis
    rw [shift_sum] at r
    rw [shift_sum,sums] at eq
    linarith only [r,eq,base_sum a ha]

/-- The middle block has a representation by at least a distinct binary
weights, all within the block. -/
theorem second_bits (a : ℕ) (ha : 16 ≤ a) :
    ∃ E : Finset ℕ, a≤E.card ∧ (∀ e∈E,e≤2*a) ∧
      3*bitsum E=4*(2:ℤ)^(2*a)+78*2^a-22 := by
  by_cases h : a%2=0
  · refine replace_bits a ha {0,2,4} {0,1,2,3,5} (by decide) (by decide) ?_ ?_
      (by decide) (by decide +kernel)
    · intro x hx
      simp [h]
      norm_num at hx ⊢
      aesop
    · intro x hx hxpar
      simp only [h,Finset.mem_insert,Finset.mem_singleton] at hx hxpar ⊢
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> omega
  · have he : a%2=1 := by omega
    refine replace_bits a ha {1,3,5} {2,6} (by decide) (by decide) ?_ ?_
      (by decide) (by decide +kernel)
    · intro x hx
      simp only [he,Finset.mem_insert,Finset.mem_singleton] at hx ⊢
      rcases hx with rfl|rfl|rfl <;> decide
    · intro x hx hxpar
      simp only [he,Finset.mem_insert,Finset.mem_singleton] at hx hxpar ⊢
      rcases hx with rfl|rfl <;> omega


end SparseWeights

/-! Explicit three-block supports, and the sparse noncollision theorem. -/
namespace SparseWeights

open Finset
open scoped BigOperators

def moments (S : Finset ℕ) (p : ℕ) : ℤ := ∑ e∈S, ((2:ℤ)^e)^p

theorem moment_shift (s p : ℕ) (F : Finset ℕ) :
    moments (shift s F) p=(2:ℤ)^(s*p)*moments F p := by
  unfold moments shift
  rw [Finset.sum_image (fun x _ y _ h => by exact Nat.add_left_cancel h),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [pow_add,mul_pow,pow_mul]

private def firstBits (a : ℕ) : Finset ℕ := insert (a+2) (Finset.range (a+1))

private theorem first_card (a : ℕ) : (firstBits a).card=a+2 := by
  simp [firstBits,Finset.card_insert_of_notMem,Finset.mem_range]

private theorem first_bound {a x : ℕ} (hx : x∈firstBits a) : x ≤ a+2 := by
  have h : x=a+2 ∨ x<a+1 := by simpa [firstBits] using hx
  omega

private theorem moment_first (a p : ℕ) :
    moments (firstBits a) p =
      (∑ k∈Finset.range (a+1),((2:ℤ)^p)^k)+((2:ℤ)^p)^(a+2) := by
  have h : a+2∉Finset.range (a+1) := by simp [Finset.mem_range]
  unfold moments firstBits
  rw [Finset.sum_insert h,add_comm]
  have powSwap (k : ℕ) : ((2:ℤ)^k)^p=((2:ℤ)^p)^k := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm k p]
  simp only [powSwap]

private theorem first_one (a : ℕ) : moments (firstBits a) 1=6*(2:ℤ)^a-1 := by
  rw [moment_first,pow_one]
  have h := geomZ 2 a
  norm_num only [Int.reduceSub,one_mul] at h
  rw [h,pow_succ (2:ℤ) a,pow_add (2:ℤ) a 2]
  ring

private theorem first_two (a : ℕ) : 3*moments (firstBits a) 2=52*(2:ℤ)^(2*a)-1 := by
  rw [moment_first,show (2:ℤ)^2=4 by decide,mul_add]
  have h := geomZ 4 a
  norm_num only [Int.reduceSub] at h
  rw [h,pow_succ (4:ℤ) a,pow_add (4:ℤ) a 2,
    show (4:ℤ)^a=(2:ℤ)^(2*a) by rw [pow_mul]; norm_num]
  ring

private theorem first_three (a : ℕ) : 7*moments (firstBits a) 3=456*(2:ℤ)^(3*a)-1 := by
  rw [moment_first,show (2:ℤ)^3=8 by decide,mul_add]
  have h := geomZ 8 a
  norm_num only [Int.reduceSub] at h
  rw [h,pow_succ (8:ℤ) a,pow_add (8:ℤ) a 2,
    show (8:ℤ)^a=(2:ℤ)^(3*a) by rw [pow_mul]; norm_num]
  ring

private def thirdBits : Finset ℕ := {0,3,9,10,15}

private theorem left_disjoint_shift (s : ℕ) (Q R : Finset ℕ)
    (h : ∀ k∈Q,k < s) : Disjoint Q (shift s R) := by
  apply Finset.disjoint_left.mpr
  intro k hk hk'
  have low := h k hk
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk'
  omega

private theorem pair_eval (i b : ℕ) :
    W b {i,i+1} = 1+3*b*2^(i+1)+2*b*(b+1)*(2^(i+1))^2 := by
  have ne : i∉({i+1}:Finset ℕ) := by simp
  have ne' : i+1∉(∅:Finset ℕ) := by simp
  rw [W_insert b i _ ne,show ({i+1}:Finset ℕ) = insert (i+1) ∅ by rfl,
    W_insert b _ _ ne',W_insert (b+1) _ _ ne', W_empty,W_empty,W_empty,
    pow_succ (2:ℕ) (i+1)]
  ring

set_option maxHeartbeats 3000000 in
theorem large_sparse (S : Finset ℕ) (i j : ℕ) (hi : 15 ≤ i)
    (hs : S.card ≤ 2*i+10) (hfar : 2*(i+1)^2+5*(i+1) < j+2) :
    W 1 S ≠ target i j := by
  classical
  intro eq
  let a := i+1
  let s := 2*a+2
  let P : Finset ℕ := {i,i+1}
  have ha : 16 ≤ a := by dsimp [a]; omega
  obtain ⟨E,hcardE,hboundE,hE⟩ := second_bits a ha
  let B := firstBits a ∪ (shift s E ∪ shift (2*s) thirdBits)
  let R := shift (s-1) B
  let v := fun k => (2:ℕ)^(k+1-s)
  have H0 : ∀ e∈firstBits a,e < s := by
    intro e he
    have := first_bound he
    dsimp [s]; omega
  have EBound : ∀ k∈shift s E,k < 2*s := by
    intro k hk
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hk
    have := hboundE e he
    dsimp [s]; omega
  have D12 : Disjoint (shift s E) (shift (2*s) thirdBits) :=
    left_disjoint_shift (2*s) _ _ EBound
  have D0 : Disjoint (firstBits a) (shift s E ∪ shift (2*s) thirdBits) := by
    apply Finset.disjoint_left.mpr
    intro k hk h
    have low := H0 k hk
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
      omega
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
      omega
  have largeR : ∀ k∈R,s-1≤k := by
    intro k hk
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hk
    omega
  have dis : Disjoint P R := by
    apply Finset.disjoint_left.mpr
    intro k hk h
    have hge := largeR k h
    simp only [P,Finset.mem_insert,Finset.mem_singleton] at hk
    dsimp [s,a] at hge
    omega
  have scl : ∀ k∈R,(2:ℕ)^(k+1)=2^(2*a+2)*v k := by
    intro k hk
    have h := largeR k hk
    change (2:ℕ)^(k+1) = 2^s*2^(k+1-s)
    rw [← pow_add,show s+(k+1-s)=k+1 by omega]
  have values (p : ℕ) :
      (∑ k∈R,(v k:ℤ)^p)=moments (firstBits a) p+
        (2:ℤ)^(s*p)*moments E p+(2:ℤ)^(2*s*p)*moments thirdBits p := by
    change (∑ k∈shift (s-1) B, (v k:ℤ)^p) = _
    unfold shift
    rw [Finset.sum_image (fun x _ y _ h => Nat.add_left_cancel h)]
    have hv : ∀ e∈B,(v (s-1+e):ℤ)^p=((2:ℤ)^e)^p := by
      intro e _
      have h : s-1+e+1-s=e := by dsimp [s]; omega
      simp [v,h,Nat.cast_pow]
    rw [Finset.sum_congr rfl hv]
    change moments B p = _
    unfold moments B
    rw [Finset.sum_union D0,Finset.sum_union D12,← add_assoc]
    change _+moments (shift s E) p+moments (shift (2*s) thirdBits) p = _
    rw [moment_shift,moment_shift]
    rfl
  have bitsE : moments E 1=bitsum E := by simp [moments,bitsum]
  have bitsThird : moments thirdBits 1=34313 := by decide +kernel
  have hx : (∑ k∈R,(v k:ℤ))=6*(2:ℤ)^a-1+
      (2:ℤ)^(2*a+2)*bitsum E+((2:ℤ)^(2*a+2))^2*34313 := by
    have e := values 1
    simp only [pow_one, Nat.mul_one,bitsE,bitsThird,first_one] at e
    simpa only [s,pow_mul,Nat.mul_comm 2 s] using e
  have hY : (∑ k∈R,(v k:ℤ)^2)=moments (firstBits a) 2+
      ((2:ℤ)^(2*a+2))^2*(moments E 2+((2:ℤ)^(2*a+2))^2*moments thirdBits 2) := by
    rw [values 2]
    simp only [← pow_mul]
    have eq : 2*s*2=s*2+s*2 := by ring
    rw [eq,pow_add]
    ring
  have hZ : (∑ k∈R,(v k:ℤ)^3)=moments (firstBits a) 3+
      ((2:ℤ)^(2*a+2))^3*(moments E 3+((2:ℤ)^(2*a+2))^3*moments thirdBits 3) := by
    rw [values 3]
    simp only [← pow_mul]
    have eq : 2*s*3=s*3+s*3 := by ring
    rw [eq,pow_add]
    ring
  have p1 : W 1 P=1+3*2^a+2^(2*a+2) := by
    rw [pair_eval]
    change 1+3*1*2^a+2*1*(1+1)*(2^a)^2 = _
    rw [show 2*a+2=a*2+2 by omega,pow_add (2:ℕ) (a*2) 2,pow_mul (2:ℕ) a 2]
    ring
  have p2 : W 2 P=1+6*2^a+12*(2^a)^2 := by rw [pair_eval]
  have p3 : W 3 P=1+9*2^a+24*(2^a)^2 := by rw [pair_eval]
  have p4 : W 4 P=1+12*2^a+40*(2^a)^2 := by rw [pair_eval]
  have H := candidate_congr a ha P R v _ _ _ _ _ dis scl p1 p2 p3 p4
    hE (first_two a) (first_three a) hx hY hZ
  let m := 6*a+21
  have msmall : m≤j := by
    have hlarge := Nat.mul_le_mul_right a ha
    change 2*a^2+5*a<j+2 at hfar
    dsimp [m]
    nlinarith
  have e : W 1 S ≡ W 1 (P∪R) [MOD 2^(m+1)] := by
    rw [eq]
    exact (target_mod i j m msmall).trans H.symm
  have allB : ∀ k∈B,k≤2*s+15 := by
    intro k hk
    rcases Finset.mem_union.mp hk with h|h
    · have := H0 k h
      omega
    · rcases Finset.mem_union.mp h with h|h
      · have := EBound k h
        omega
      · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
        simp only [thirdBits,Finset.mem_insert,Finset.mem_singleton] at he
        omega
  have all : ∀ k∈P∪R,k < m := by
    intro k hk
    rcases Finset.mem_union.mp hk with h|h
    · simp only [P,Finset.mem_insert,Finset.mem_singleton] at h
      dsimp [m,a]
      omega
    · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
      have := allB r hr
      dsimp [m,s] at *
      omega
  have projectEq := equal_cuts S (P∪R) m e
  have cut_eq : cut (P∪R) m = P∪R := Finset.filter_true_of_mem all
  rw [cut_eq] at projectEq
  have hsize : (P∪R).card ≤ S.card := by
    rw [←projectEq]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  rw [Finset.card_union_of_disjoint dis,shift_card,Finset.card_union_of_disjoint D0,
    Finset.card_union_of_disjoint D12,shift_card,shift_card,first_card] at hsize
  have hP : P.card=2 := by simp [P,Finset.card_insert_of_notMem]
  have hT : thirdBits.card=5 := by decide +kernel
  dsimp [a] at *
  omega

theorem sparse_step : OMA.R_oeis_a359795_R1_H1_R1_H1_R1.H1 := by
  intro S i j _ _ _ hs hsep hfar below _ eq
  have he : W 1 S=target i j := by
    simpa only [W,target,Nat.one_ascFactorial] using eq
  by_cases h : i≤14
  · exact finite_sparse S i j h hs hsep hfar below he
  · exact large_sparse S i j (by omega) hs hfar he


end SparseWeights

theorem OMA.solution : OMA.R_oeis_a359795_R1_H1_R1_H1_R1.H1 :=
  SparseWeights.sparse_step
