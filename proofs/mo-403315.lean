import OMAStatements.S_mo_403315

open OMA.S_mo_403315
open scoped BigOperators

namespace OMA.P_mo_403315
variable {R : Type} [CommRing R] {g : ℕ}

lemma psub (x y z : Lattice R g) :
    pairing (x - y) z = pairing x z - pairing y z := by
  simp only [pairing, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  change (_ - _) * _ - (_ - _) * _ = _
  ring

lemma psmul (r : R) (x y : Lattice R g) :
    pairing (r • x) y = r * pairing x y := by
  simp only [pairing, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  change (r * _) * _ - (r * _) * _ = _
  ring

lemma pneg (x y : Lattice R g) : pairing x y = -pairing y x := by
  simp only [pairing, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

lemma pself (x : Lattice R g) : pairing x x = 0 := by
  simp [pairing, mul_comm]

lemma psub' (x y z : Lattice R g) :
    pairing x (y-z) = pairing x y - pairing x z := by
  rw [pneg x (y-z), psub, pneg y x, pneg z x]
  ring

lemma psmul' (r : R) (x y : Lattice R g) :
    pairing x (r • y) = r * pairing x y := by
  rw [pneg x (r • y), psmul, pneg y x]
  ring

lemma psecond (x : Lattice R g) (i : ℕ) (hi : i < g) :
    pairing x (second i) = (x ⟨i,hi⟩).1 := by
  classical
  simp only [pairing, second, mul_zero, sub_zero, mul_ite, mul_one]
  rw [Finset.sum_eq_single (⟨i,hi⟩ : Fin g)]
  · simp
  · intro k hk hne
    have h : k.val ≠ i := fun h => hne (Fin.ext h)
    simp [h]
  · simp

lemma pfirst (x : Lattice R g) (i : ℕ) (hi : i < g) :
    pairing x (first i) = -(x ⟨i,hi⟩).2 := by
  classical
  simp only [pairing, first, mul_zero, zero_sub, mul_ite, mul_one]
  rw [Finset.sum_eq_single (⟨i,hi⟩ : Fin g)]
  · simp
  · intro k hk hne
    have h : k.val ≠ i := fun h => hne (Fin.ext h)
    simp [h]
  · simp

lemma ff (i j : ℕ) : pairing (second i : Lattice R g) (second j) = 0 := by
  simp [pairing, second]

def tw (v : Lattice R g) : Equiv.Perm (Lattice R g) where
  toFun := twistAction v 1
  invFun := twistAction v (-1)
  left_inv x := by
    simp only [twistAction, psub, psmul, pself, mul_zero, sub_zero, one_mul, neg_mul]
    module
  right_inv x := by
    simp only [twistAction, psub, psmul, pself, mul_zero, sub_zero, one_mul, neg_mul]
    module

lemma tw_mem (odd : Bool) (k : ℕ) (hk : 0 < k)
    (hb : k ≤ 2*g + (if odd then 1 else 0)) :
    tw (cycle k : Lattice R g) ∈ monodromy R g odd :=
  Subgroup.subset_closure ⟨k,hk,hb,fun _ => rfl⟩

lemma tw_pair (v x y : Lattice R g) :
    pairing (tw v x) (tw v y) = pairing x y := by
  change pairing (twistAction v 1 x) (twistAction v 1 y) = _
  simp only [twistAction, psub, psub', psmul, psmul', pself, mul_zero, sub_zero, one_mul]
  rw [pneg v y]
  ring

lemma tw_sub (v x y : Lattice R g) : tw v (x-y) = tw v x - tw v y := by
  change twistAction v 1 (x-y) = twistAction v 1 x - twistAction v 1 y
  simp only [twistAction, psub, one_mul]
  module

lemma tw_smul (v x : Lattice R g) (r : R) : tw v (r • x) = r • tw v x := by
  change twistAction v 1 (r • x) = r • twistAction v 1 x
  simp only [twistAction, psmul, one_mul]
  module

def sw (a b c : Lattice R g) : Equiv.Perm (Lattice R g) :=
  tw c * tw a * tw b * tw c

lemma sw_formula (a b c x : Lattice R g)
    (hab : pairing a b = 0) (hac : pairing a c = 1) (hbc : pairing b c = -1) :
    sw a b c x = x - (pairing x b - pairing x a) • c -
      (pairing x a + pairing x c) • a - (pairing x b - pairing x c) • b := by
  have hba : pairing b a = 0 := by rw [pneg b a, hab, neg_zero]
  have hca : pairing c a = -1 := by rw [pneg c a,hac]
  have hcb : pairing c b = 1 := by rw [pneg c b,hbc,neg_neg]
  change twistAction c 1 (twistAction a 1 (twistAction b 1 (twistAction c 1 x))) = _
  simp only [twistAction, psub, psmul, hab, hba, hac, hbc, hca, hcb, pself,
    mul_zero, sub_zero, one_mul, mul_one, mul_neg, neg_mul]
  module

lemma sw_pair (a b c x y : Lattice R g) :
    pairing (sw a b c x) (sw a b c y) = pairing x y := by
  change pairing (tw c (tw a (tw b (tw c x)))) (tw c (tw a (tw b (tw c y)))) = _
  simp only [tw_pair]

lemma sw_sub (a b c x y : Lattice R g) :
    sw a b c (x-y) = sw a b c x - sw a b c y := by
  change tw c (tw a (tw b (tw c (x-y)))) = tw c (tw a (tw b (tw c x))) - tw c (tw a (tw b (tw c y)))
  simp only [tw_sub]

lemma sw_smul (a b c x : Lattice R g) (r : R) :
    sw a b c (r • x) = r • sw a b c x := by
  change tw c (tw a (tw b (tw c (r • x)))) = r • tw c (tw a (tw b (tw c x)))
  simp only [tw_smul]

def swap (i : ℕ) : Equiv.Perm (Lattice R g) :=
  sw (second i) (second (i+1)) (first (i+1) - first i)

lemma swap_mem (odd : Bool) (i : ℕ) (hi : i+1 < g) :
    (swap i : Equiv.Perm (Lattice R g)) ∈ monodromy R g odd := by
  have h1 : cycle (2*(i+1)) = (second i : Lattice R g) := by
    unfold cycle
    split <;> first | congr 1 <;> omega | omega
  have h2 : cycle (2*(i+2)) = (second (i+1) : Lattice R g) := by
    unfold cycle
    split <;> first | congr 1 <;> omega | omega
  have h3 : cycle (2*(i+1)+1) = (first (i+1) - first i : Lattice R g) := by
    unfold cycle
    split
    · omega
    · have h : (2*(i+1)+1)/2 = i+1 := by omega
      rw [h]
      simp
  have m1 := tw_mem (R:=R) (g:=g) odd (2*(i+1)) (by omega) (by split <;> omega)
  have m2 := tw_mem (R:=R) (g:=g) odd (2*(i+2)) (by omega) (by split <;> omega)
  have m3 := tw_mem (R:=R) (g:=g) odd (2*(i+1)+1) (by omega) (by split <;> omega)
  rw [h1] at m1
  rw [h2] at m2
  rw [h3] at m3
  exact mul_mem (mul_mem (mul_mem m3 m1) m2) m3

lemma pairC (i k : ℕ) (hi : i+1 < g) :
    pairing (second k : Lattice R g) (first (i+1) - first i) =
      (if k=i then 1 else 0) - (if k=i+1 then 1 else 0) := by
  rw [psub', pfirst _ _ hi, pfirst _ _ (by omega)]
  simp [second, eq_comm]
  ring

lemma swap_f (i k : ℕ) (hi : i+1 < g) :
    swap (R:=R) (g:=g) i (second k) =
      second (if k=i then i+1 else if k=i+1 then i else k) := by
  unfold swap
  rw [sw_formula _ _ _ _ (ff _ _) (by rw [pairC _ _ hi]; simp)
    (by rw [pairC _ _ hi]; simp)]
  rw [ff,ff,pairC _ _ hi]
  by_cases h : k=i
  · subst k
    simp
  · by_cases h' : k=i+1
    · subst k
      simp
    · simp [h,h']

def root (i j : ℕ) (t : R) (x : Lattice R g) : Lattice R g :=
  x - (t * pairing x (second j)) • second i - (t * pairing x (second i)) • second j

lemma root_add (i j : ℕ) (s t : R) (x : Lattice R g) :
    root i j s (root i j t x) = root i j (s+t) x := by
  simp only [root, psub, psmul, ff, mul_zero, sub_zero]
  module

lemma root_zero (i j : ℕ) (x : Lattice R g) : root i j (0:R) x = x := by simp [root]

def rp (i j : ℕ) (t : R) : Equiv.Perm (Lattice R g) where
  toFun := root i j t
  invFun := root i j (-t)
  left_inv x := by rw [root_add, neg_add_cancel,root_zero]
  right_inv x := by rw [root_add, add_neg_cancel,root_zero]

lemma adj_root (odd : Bool) (i : ℕ) (hi : i+1 < g) :
    rp (R:=R) (g:=g) i (i+1) 2 ∈ monodromy R g odd := by
  have he : swap (R:=R) (g:=g) i * swap i = rp i (i+1) 2 := by
    apply Equiv.ext
    intro x
    change swap i (swap i x) = root i (i+1) 2 x
    have hA : pairing (second i : Lattice R g) (first (i+1)-first i) = 1 := by
      rw [pairC _ _ hi]; simp
    have hB : pairing (second (i+1) : Lattice R g) (first (i+1)-first i) = -1 := by
      rw [pairC _ _ hi]; simp
    have hCA : pairing (first (i+1)-first i : Lattice R g) (second i) = -1 := by
      rw [pneg _ (second i), hA]
    have hCB : pairing (first (i+1)-first i : Lattice R g) (second (i+1)) = 1 := by
      rw [pneg _ (second (i+1)), hB,neg_neg]
    unfold swap
    rw [sw_formula _ _ _ _ (ff _ _) hA hB, sw_formula _ _ _ _ (ff _ _) hA hB]
    simp only [root, psub, psmul, ff, hA,hB,hCA,hCB,pself,mul_zero,sub_zero,mul_one,mul_neg,neg_mul]
    module
  rw [← he]
  exact mul_mem (swap_mem odd i hi) (swap_mem odd i hi)

lemma root_mem (odd : Bool) (i j : ℕ) (hij : i < j) (hj : j < g) :
    rp (R:=R) (g:=g) i j 2 ∈ monodromy R g odd := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i=j
    · subst j
      exact adj_root odd i hj
    · have hj' : j+1 < g := hj
      have hij' : i < j := by omega
      have hm := ih hij' (by omega)
      have hs := swap_mem (R:=R) odd j hj'
      have he : swap (R:=R) (g:=g) j * rp i j 2 = rp i (j+1) 2 * swap j := by
        apply Equiv.ext
        intro x
        change swap j (root i j 2 x) = root i (j+1) 2 (swap j x)
        have ha : swap (R:=R) (g:=g) j (second i) = second i := by
          rw [swap_f _ _ hj']; simp [ne_of_lt hij', show i ≠ j+1 by omega]
        have hb : swap (R:=R) (g:=g) j (second j) = second (j+1) := by
          rw [swap_f _ _ hj']; simp
        have hpa : pairing (swap (R:=R) j x) (second i) = pairing x (second i) := by
          calc
            _ = pairing (swap j x) (swap j (second i)) := by rw [ha]
            _ = _ := sw_pair (second j : Lattice R g) (second (j+1))
              (first (j+1)-first j) x (second i)
        have hpb : pairing (swap (R:=R) j x) (second (j+1)) = pairing x (second j) := by
          calc
            _ = pairing (swap j x) (swap j (second j)) := by rw [hb]
            _ = _ := sw_pair (second j : Lattice R g) (second (j+1))
              (first (j+1)-first j) x (second j)
        unfold root
        change sw _ _ _ (_ - _ - _) = _
        rw [sw_sub,sw_sub,sw_smul,sw_smul]
        change swap j x - _ • swap j (second i) - _ • swap j (second j) = _
        rw [ha,hb,hpa,hpb]
      have hm' := mul_mem hs hm
      rw [he] at hm'
      have := mul_mem hm' (inv_mem hs)
      rwa [mul_assoc,mul_inv_cancel,mul_one] at this

lemma root_pow (i j : ℕ) (m : ℤ) (x : Lattice R g) :
    (rp i j (2:R) ^ m) x = root i j (2*(m:R)) x := by
  induction m generalizing x with
  | zero => simp [root_zero]
  | succ n ih =>
    rw [zpow_add_one]
    change (rp i j (2:R) ^ (n:ℤ)) (root i j 2 x) = _
    rw [ih,root_add]
    congr 1
    push_cast
    ring
  | pred n ih =>
    rw [zpow_sub_one]
    change (rp i j (2:R) ^ (-(n:ℤ))) (root i j (-2) x) = _
    rw [ih,root_add]
    congr 1
    push_cast
    ring

lemma short_eq (i j : ℕ) (h : i%2=j%2) (t : R) (x : Lattice R g) :
    shortRoot i j t x = root i j t x := by
  have hp : (i+1)%2=(j+1)%2 := by omega
  unfold shortRoot paperP paperQ root
  rw [← hp]
  split <;> simp_all

def castL (x : Lattice ℤ 3) : Lattice ℚ 3 := fun k => (((x k).1 : ℚ), ((x k).2 : ℚ))

def integral (x : Lattice ℚ 3) : Prop :=
  ∃ y : Lattice ℤ 3, x = castL y

lemma cast_cycle (k : ℕ) : castL (cycle k) = cycle k := by
  unfold cycle
  split
  · ext i <;> simp [castL,second]
  · split <;> ext i <;> simp [castL, first] <;> split <;> simp

lemma cast_pair (x y : Lattice ℤ 3) : pairing (castL x) (castL y) = ((pairing x y : ℤ) : ℚ) := by
  simp [pairing,castL]

lemma int_tw (k : ℕ) (t : ℤ) (x : Lattice ℤ 3) :
    twistAction (cycle k) (t:ℚ) (castL x) = castL (twistAction (cycle k) t x) := by
  rw [← cast_cycle k]
  simp only [twistAction,cast_pair]
  ext i <;> simp [castL]

lemma inv_tw (v : Lattice R g) (x : Lattice R g) :
    (tw v)⁻¹ x = twistAction v (-1) x := rfl

lemma integrals (w : Equiv.Perm (Lattice ℚ 3)) (hw : w ∈ monodromy ℚ 3 false) :
    ∀ x, integral x → integral (w x) := by
  let S : Subgroup (Equiv.Perm (Lattice ℚ 3)) :=
    { carrier := {w | (∀ x, integral x → integral (w x)) ∧ (∀ x, integral x → integral (w⁻¹ x))}
      one_mem' := ⟨fun _ h => h, fun _ h => h⟩
      mul_mem' := by
        intro a b ha hb
        exact ⟨fun x hx => ha.1 _ (hb.1 _ hx), fun x hx => hb.2 _ (ha.2 _ hx)⟩
      inv_mem' := by
        intro a ha
        exact ⟨ha.2,by simpa using ha.1⟩ }
  have hm : monodromy ℚ 3 false ≤ S := by
    apply (Subgroup.closure_le S).mpr
    rintro a ⟨k,hk,hb,ha⟩
    have e : a = tw (cycle k) := Equiv.ext ha
    subst a
    constructor
    · rintro x ⟨y,rfl⟩
      exact ⟨twistAction (cycle k) 1 y, by simpa [tw,castL] using int_tw k 1 y⟩
    · rintro x ⟨y,rfl⟩
      exact ⟨twistAction (cycle k) (-1) y, by simpa [castL,inv_tw] using int_tw k (-1) y⟩
  exact (hm hw).1

end OMA.P_mo_403315
open OMA.P_mo_403315

theorem OMA.solution : type_of% @OMA.S_mo_403315.main := by
  constructor
  · intro R _ g odd i j hij hj hp
    refine ⟨rp i j 2,root_mem odd i j hij hj,?_⟩
    intro m x
    rw [short_eq _ _ hp, root_pow]
  · intro w hw
    refine ⟨first 0,?_⟩
    intro he
    have hx := integrals w hw (first 0) ⟨first 0, by ext k <;> simp [first,castL] <;> split <;> simp⟩
    rw [he,short_eq _ _ (by decide)] at hx
    obtain ⟨y,hy⟩ := hx
    have hh := congrArg (fun x : Lattice ℚ 3 => (x ⟨2,by decide⟩).2) hy
    norm_num [root,psecond _ _ (by decide : 0 < 3),psecond _ _ (by decide : 2 < 3),first,second,castL] at hh
    have h : (2 * (y ⟨2,by decide⟩).2 : ℤ) = -1 := by exact_mod_cast (show (2:ℚ) * ((y ⟨2,by decide⟩).2 : ℚ) = -1 by linarith)
    omega
