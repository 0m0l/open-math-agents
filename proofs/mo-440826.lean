import OMAStatements.S_mo_440826
import Mathlib

open Filter Set
open scoped Topology
open OMA.S_mo_440826

namespace OMA.Aux440826

variable {k : ℕ} {a : Fin k → ℝ} {d : ℝ}

theorem hdiff (ha : ∀ i, 0 < a i) (s : Signs k) (x y : Site k) :
    height a s x - height a s y ≤ weightedDist a x y := by
  unfold height weightedDist
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  cases hs : s i <;> simp only [Bool.false_eq_true,if_false,if_true,neg_sub_neg]
  · rw [← mul_sub,abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (ha i).le
  · rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (ha i).le

theorem hasSign (x y : Site k) : ∃ s : Signs k,
    height a s x - height a s y = weightedDist a x y := by
  classical
  refine ⟨fun i => decide (y i ≤ x i),?_⟩
  unfold height weightedDist
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : y i ≤ x i
  · simp [h,abs_of_nonneg (sub_nonneg.mpr (show (y i:ℝ) ≤ x i by exact_mod_cast h)),mul_sub]
  · simp [h,abs_of_nonpos (sub_nonpos.mpr (show (x i:ℝ) ≤ y i by exact_mod_cast (le_of_not_ge h))),mul_sub]
    ring

theorem stripsGood (w : Signs k → Site k) : Admissible a d (strips a d w) := by
  classical
  intro x hx y hy
  obtain ⟨s,hs⟩ := hasSign (a := a) x y
  rw [← hs]
  have hx' := (Finset.mem_filter.mp hx).2 s
  have hy' := (Finset.mem_filter.mp hy).2 s
  linarith

theorem winner (ha : ∀ i, 0 < a i) (hd : 0 ≤ d) : ∃ w ∈ candidates a d,
    Admissible a d (strips a d w) ∧ (strips a d w).card = largest a d := by
  classical
  have hz : (0 : Site k) ∈ box a d := by
    apply Fintype.mem_piFinset.mpr
    intro i
    simp [Int.floor_nonneg.mpr (div_nonneg hd (ha i).le)]
  obtain ⟨w,hw,he⟩ := (candidates a d).exists_mem_eq_sup ⟨fun _ => 0,Fintype.mem_piFinset.mpr fun _ => hz⟩
    (fun w => (strips a d w).card)
  exact ⟨w,hw,stripsGood w,he.symm⟩

theorem dominates (ha : ∀ i, 0 < a i) (hd : 0 ≤ d) (S : Finset (Site k)) (hS : Admissible a d S) :
    S.card ≤ largest a d := by
  classical
  obtain h0 | hne := S.eq_empty_or_nonempty
  · simp [h0]
  choose m mm mn using fun i : Fin k => S.exists_min_image (fun x => x i) hne
  let f := fun (x : Site k) (i : Fin k) => x i - m i i
  have hf : Function.Injective f := by intro x y h; ext i; simpa [f] using congrFun h i
  have hbox (x) (hx : x ∈ S) : f x ∈ box a d := by
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_Icc.mpr
    have hh := mn i x hx
    refine ⟨sub_nonneg.mpr hh,Int.le_floor.mpr ?_⟩
    rw [le_div_iff₀ (ha i)]
    have hterm := Finset.single_le_sum (f := fun j => a j * |(x j:ℝ)-(m i j:ℝ)|)
      (fun j _ => mul_nonneg (ha j).le (abs_nonneg _)) (Finset.mem_univ i)
    have hle := hterm.trans (hS x hx (m i) (mm i))
    rw [abs_of_nonneg (sub_nonneg.mpr (show (m i i:ℝ) ≤ x i by exact_mod_cast hh))] at hle
    simpa [f,mul_comm] using hle
  choose v vm vn using fun s : Signs k => S.exists_min_image (fun x => height a s (f x)) hne
  let w := fun s => f (v s)
  have hw : w ∈ candidates a d := Fintype.mem_piFinset.mpr fun s => hbox _ (vm s)
  have htrans (x y) : weightedDist a (f x) (f y) = weightedDist a x y := by simp [weightedDist,f]
  have hsub : S.image f ⊆ strips a d w := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_filter.mpr ⟨hbox x hx,fun s => ⟨vn s x hx,?_⟩⟩
    have hh := (hdiff ha s (f x) (f (v s))).trans ((htrans x (v s)) ▸ hS x hx (v s) (vm s))
    change _ ≤ height a s (f (v s)) + d
    linarith
  rw [← Finset.card_image_of_injective S hf]
  exact (Finset.card_le_card hsub).trans (Finset.le_sup (f := fun u => (strips a d u).card) hw)


def cut (x : Site (k+1)) : Site k := fun i => x i.succ

noncomputable def column (S : Finset (Site (k+1))) (y : Site k) : Finset ℤ :=
  (S.filter (fun x => cut x = y)).image fun x => x 0

theorem columnCard (S : Finset (Site (k+1))) (y : Site k) :
    (column S y).card = (S.filter (fun x => cut x = y)).card := by
  classical
  apply Finset.card_image_iff.mpr
  intro u hu v hv h
  have he := (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
  exact funext (Fin.cases h (fun i => congrFun he i))

theorem extremes (U V : Finset ℤ) {j : ℕ} (hU : j < U.card) (hV : j < V.card) :
    ∃ r ∈ U, ∃ s ∈ V, (j:ℝ) ≤ |(r:ℝ)-s| := by
  have diam (W : Finset ℤ) (h : j < W.card) :
      ∃ lo ∈ W, ∃ hi ∈ W, (j:ℤ) ≤ hi-lo := by
    have hn : W.Nonempty := Finset.card_pos.mp (by omega)
    let lo := W.min' hn
    let hi := W.max' hn
    have hl := W.min'_mem hn
    have hh := W.max'_mem hn
    have hs : W ⊆ Finset.Icc lo hi := fun z hz => Finset.mem_Icc.mpr ⟨W.min'_le z hz,W.le_max' z hz⟩
    have hh' := Finset.card_le_card hs
    rw [Int.card_Icc] at hh'
    exact ⟨lo,hl,hi,hh,by omega⟩
  obtain ⟨a,ha,b,hb,hab⟩ := diam U hU
  obtain ⟨c,hc,d,hd,hcd⟩ := diam V hV
  by_cases hh : (j:ℤ) ≤ b-c
  · exact ⟨b,hb,c,hc,(show (j:ℝ) ≤ (b:ℝ)-c by exact_mod_cast hh).trans (le_abs_self _)⟩
  · refine ⟨a,ha,d,hd,?_⟩
    rw [abs_sub_comm]
    have he : (j:ℤ) ≤ d-a := by omega
    exact (show (j:ℝ) ≤ (d:ℝ)-a by exact_mod_cast he).trans (le_abs_self _)

noncomputable def layer (S : Finset (Site (k+1))) (j : ℕ) :=
  (S.image cut).filter (fun y => j < (column S y).card)

theorem layerBound {a : Fin (k+1) → ℝ} (ha : 0 < a 0) {S : Finset (Site (k+1))}
    (hS : Admissible a d S) (j : ℕ) :
    Admissible (fun i => a i.succ) (d - a 0*j) (layer S j) := by
  classical
  intro x hx y hy
  obtain ⟨u,hu,v,hv,hd⟩ := extremes (column S x) (column S y) (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hv
  have hUS := (Finset.mem_filter.mp hU).1
  have hVS := (Finset.mem_filter.mp hV).1
  obtain rfl := (Finset.mem_filter.mp hU).2
  obtain rfl := (Finset.mem_filter.mp hV).2
  have h := hS U hUS V hVS
  unfold weightedDist at *
  rw [Fin.sum_univ_succ] at h
  change (∑ i : Fin k, a i.succ * |(U i.succ:ℝ)-V i.succ|) ≤ _
  linarith [mul_le_mul_of_nonneg_left hd ha.le]

theorem layerCount (S : Finset (Site (k+1))) {M : ℕ} (hM : ∀ y ∈ S.image cut, (column S y).card ≤ M) :
    S.card = ∑ j ∈ Finset.range M, (layer S j).card := by
  classical
  rw [Finset.card_eq_sum_card_image cut S]
  simp only [layer,Finset.card_filter]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  rw [← Finset.card_filter,← Finset.card_filter,← columnCard]
  have he : (Finset.range M).filter (fun j => j < (column S y).card) = Finset.range (column S y).card := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range,and_iff_right_iff_imp]
    exact fun h => h.trans_le (hM y hy)
  simp [he]

theorem sumPower {A h : ℝ} {M : ℕ} (k : ℕ) (hh : 0 < h) (hA : 0 ≤ A)
    (hM : ∀ j < M, 0 ≤ A-h*j) :
    (∑ j ∈ Finset.range M, ((k:ℝ)+1)*h*(A-h*j)^k) ≤ (A+h)^(k+1) := by
  let F := fun j : ℕ => (A+h-h*j)^(k+1)
  have h1 (j) (hj : j < M) : ((k:ℝ)+1)*h*(A-h*j)^k ≤ F j - F (j+1) := by
    have hp := pow_add_mul_le_add_pow (b := h) (hM j hj) (by linarith [hM j hj]) (k+1)
    simp only [Nat.add_sub_cancel,Nat.cast_add_one] at hp
    have e : A+h-h*(j+1) = A-h*j := by ring
    simpa only [F,Nat.cast_add_one,e,show A+h-h*j = A-h*j+h by ring] using
      (show ((k:ℝ)+1)*h*(A-h*j)^k ≤ (A-h*j+h)^(k+1)-(A-h*j)^(k+1) by linarith)
  have htail : 0 ≤ F M := by
    cases M with
    | zero => simp [F]; positivity
    | succ m =>
      have hh' := hM m (by omega)
      have he : A+h-h*((m:ℝ)+1) = A-h*m := by ring
      simpa [F,he] using pow_nonneg hh' (k+1)
  calc
    _ ≤ ∑ j ∈ Finset.range M, (F j - F (j+1)) := Finset.sum_le_sum fun j hj => h1 j (Finset.mem_range.mp hj)
    _ = F 0 - F M := Finset.sum_range_sub' _ _
    _ ≤ _ := by simpa [F] using sub_le_self (F 0) htail


theorem upper (k : ℕ) (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) (d : ℝ) (hd : 0 ≤ d)
    (S : Finset (Site k)) (hS : Admissible a d S) :
    (S.card:ℝ)*((k.factorial:ℝ)*∏ i, a i) ≤ (d+∑ i, a i)^k := by
  classical
  induction k generalizing d with
  | zero =>
    have h1 := S.card_le_univ
    simpa using (show (S.card:ℝ) ≤ 1 by exact_mod_cast (show S.card ≤ 1 by simpa [Site] using h1))
  | succ k ih =>
    obtain h | hn := S.eq_empty_or_nonempty
    · simp only [h,Finset.card_empty,Nat.cast_zero,zero_mul]
      exact pow_nonneg (add_nonneg hd (Finset.sum_nonneg fun i _ => (ha i).le)) _
    let T := S.image cut
    let M := T.sup fun y => (column S y).card
    have hM : ∀ y ∈ T, (column S y).card ≤ M := fun y hy => Finset.le_sup (f := fun y => (column S y).card) hy
    obtain ⟨w,hw,hW⟩ := T.exists_mem_eq_sup (hn.image _) (fun y => (column S y).card)
    have hpos (j) (hj : j < M) : 0 ≤ d-a 0*j := by
      have hwm : w ∈ layer S j := Finset.mem_filter.mpr ⟨hw,hW ▸ hj⟩
      simpa [weightedDist] using layerBound (ha 0) hS j w hwm w hwm
    let A := ∑ i : Fin k, a i.succ
    let B := (k.factorial:ℝ)*∏ i : Fin k, a i.succ
    have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => (ha _).le
    have hsum := sumPower (A := d+A) (h := a 0) k (ha 0) (add_nonneg hd hA)
      (fun j hj => by linarith [hpos j hj])
    have hb : (S.card:ℝ) = ∑ j ∈ Finset.range M, ((layer S j).card:ℝ) := by exact_mod_cast layerCount S hM
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,Fin.prod_univ_succ,Fin.sum_univ_succ,hb]
    calc
      _ = ∑ j ∈ Finset.range M, (((k:ℝ)+1)*a 0)*(((layer S j).card:ℝ)*B) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        dsimp [B]; ring
      _ ≤ ∑ j ∈ Finset.range M, (((k:ℝ)+1)*a 0)*((d-a 0*j)+A)^k := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left
          (ih _ (fun i => ha i.succ) _ (hpos j (Finset.mem_range.mp hj)) _ (layerBound (ha 0) hS j)) (mul_nonneg (by positivity) (ha 0).le)
      _ = ∑ j ∈ Finset.range M, (((k:ℝ)+1)*a 0)*(d+A-a 0*j)^k := by
        apply Finset.sum_congr rfl
        intro j _
        rw [show d-a 0*j+A = d+A-a 0*j by ring]
      _ ≤ _ := by simpa only [add_assoc,add_comm A (a 0)] using hsum


noncomputable def levels {M : ℕ} (x : Fin k → Fin M) : Fin (k+1) → ℤ :=
  Fin.cons 0 (fun i => (x (Tuple.sort x i)).val)

theorem levelsMono {M : ℕ} (x : Fin k → Fin M) : Monotone (levels x) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases <;> simp [levels]
  | succ i =>
    cases j using Fin.cases with
    | zero => exact False.elim ((not_lt_of_ge hij) (Fin.succ_pos i))
    | succ j =>
      change ((x (Tuple.sort x i)).val:ℤ) ≤ (x (Tuple.sort x j)).val
      exact_mod_cast (show (x (Tuple.sort x i)).val ≤ (x (Tuple.sort x j)).val from
        Tuple.monotone_sort x (Fin.succ_le_succ_iff.mp hij))

noncomputable def encode {M : ℕ} (x : Fin k → Fin M) (s : Signs k) (i : Fin k) : ℤ :=
  let z := levels x i.succ - levels x i.castSucc
  if s i then z+1 else -(z+1)

theorem encodeAbs {M : ℕ} (x : Fin k → Fin M) (s : Signs k) (i : Fin k) :
    |encode x s i| = levels x i.succ - levels x i.castSucc+1 := by
  have h := levelsMono x (Fin.castSucc_le_succ i)
  unfold encode
  cases hs : s i <;> simp only [Bool.false_eq_true,if_false,if_true,abs_neg] <;> apply abs_of_nonneg <;> omega

theorem encodeBound {M : ℕ} (x : Fin k → Fin M) (s : Signs k) :
    (∑ i, |encode x s i|) ≤ (M:ℤ)+k := by
  simp_rw [encodeAbs,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have h1 := Fin.sum_univ_succ (levels x)
  have h2 := Fin.sum_univ_castSucc (levels x)
  have h3 : levels x 0 = 0 := rfl
  have h4 (i) : levels x i ≤ (M:ℤ) := by
    cases i using Fin.cases with
    | zero => simp [levels]
    | succ i =>
      change ((x (Tuple.sort x i)).val:ℤ) ≤ M
      exact_mod_cast (x (Tuple.sort x i)).isLt.le
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  linarith [h4 (Fin.last k)]

theorem encodeAudited {M : ℕ} {x y : Fin k → Fin M} {s t : Signs k} (hp : Tuple.sort x = Tuple.sort y)
    (h : encode x s = encode y t) : x = y ∧ s = t := by
  have hd (i : Fin k) : levels x i.succ - levels x i.castSucc = levels y i.succ - levels y i.castSucc := by
    have hh := congrArg abs (congrFun h i)
    rw [encodeAbs,encodeAbs] at hh
    omega
  have he (i : Fin (k+1)) : levels x i = levels y i := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => have := hd i; omega
  constructor
  · funext j
    obtain ⟨i,rfl⟩ := (Tuple.sort x).surjective j
    have hh := he i.succ
    simp [levels,← hp] at hh
    exact Fin.ext hh
  · funext i
    have hh := congrFun h i
    have hx := levelsMono x (Fin.castSucc_le_succ i)
    have hy := levelsMono y (Fin.castSucc_le_succ i)
    cases hs : s i <;> cases ht : t i <;> simp_all [encode] <;> omega

theorem rawSites (k M : ℕ) : ∃ Z : Finset (Site k),
    M^k * 2^k ≤ k.factorial * Z.card ∧ ∀ z ∈ Z, (∑ i, |z i|) ≤ (M:ℤ)+k := by
  classical
  let D := (Fin k → Fin M) × Signs k
  let z := fun w : D => encode w.1 w.2
  let Z := Finset.univ.image z
  let f : D → Equiv.Perm (Fin k) × Z := fun w => (Tuple.sort w.1,⟨z w,Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩⟩)
  have hf : Function.Injective f := by
    intro w u h
    have he := encodeAudited (congrArg Prod.fst h) (congrArg (fun p : Equiv.Perm (Fin k) × Z => p.2.val) h)
    exact Prod.ext he.1 he.2
  refine ⟨Z,?_,?_⟩
  · simpa [D,Signs,Fintype.card_perm] using Fintype.card_le_of_injective f hf
  · intro v hv
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hv
    exact encodeBound w.1 w.2


theorem average (ha : ∀ i, 0 < a i) (hd : 0 ≤ d) (R : ℝ) (hR : 0 < R)
    (w : Fin k → ℕ) (hw : ∀ i, 0 < w i) (hw' : ∀ i, 2*R*a i ≤ d*w i)
    (Z : Finset (Site k)) (hZ : ∀ z ∈ Z, (∑ i, |(z i:ℝ)|) ≤ R) :
    Z.card ≤ (∏ i, w i)*largest a d := by
  classical
  let rem := fun (z : Site k) (i : Fin k) => z i % (w i:ℤ)
  let quo := fun (z : Site k) (i : Fin k) => z i / (w i:ℤ)
  let P := Fintype.piFinset (fun i => Finset.Ico (0:ℤ) (w i))
  have hwz (i : Fin k) : 0 < (w i:ℤ) := by exact_mod_cast hw i
  have hz (z : Site k) (i : Fin k) : rem z i + (w i:ℤ)*quo z i = z i := Int.emod_add_mul_ediv _ _
  have hmap : (Z : Set (Site k)).MapsTo rem P := fun z _ => Fintype.mem_piFinset.mpr
    fun i => Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (hwz i).ne',Int.emod_lt_of_pos _ (hwz i)⟩
  have hf (r : Site k) : (Z.filter (fun z => rem z = r)).card ≤ largest a d := by
    let F := Z.filter (fun z => rem z = r)
    have inj : Set.InjOn quo (F : Set (Site k)) := by
      intro x hx y hy hh
      have hr := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
      funext i
      rw [← hz x i,← hz y i,congrFun hr i,congrFun hh i]
    rw [← Finset.card_image_iff.mpr inj]
    apply dominates ha hd
    intro u hu v hv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    have hr := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    have hterm (i : Fin k) : (2*R)*(a i*|(quo x i:ℝ)-quo y i|) ≤ d*(|(x i:ℝ)|+|(y i:ℝ)|) := by
      have hi : (w i:ℤ)*(quo x i-quo y i) = x i-y i := by
        rw [mul_sub,← hz x i,← hz y i,congrFun hr i]
        ring
      have hi' : (w i:ℝ)*|(quo x i:ℝ)-quo y i| = |(x i:ℝ)-y i| := by
        have e : (w i:ℝ)*((quo x i:ℝ)-quo y i) = (x i:ℝ)-y i := by exact_mod_cast hi
        rw [← e,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (w i:ℝ))]
      calc
        _ = (2*R*a i)*|(quo x i:ℝ)-quo y i| := by ring
        _ ≤ (d*w i)*|(quo x i:ℝ)-quo y i| := mul_le_mul_of_nonneg_right (hw' i) (abs_nonneg _)
        _ = d*|(x i:ℝ)-y i| := by rw [mul_assoc,hi']
        _ ≤ _ := mul_le_mul_of_nonneg_left (abs_sub _ _) hd
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
    simp only [← Finset.mul_sum,Finset.sum_add_distrib] at hsum
    have hx' := hZ x (Finset.mem_filter.mp hx).1
    have hy' := hZ y (Finset.mem_filter.mp hy).1
    change (∑ i, a i*|(quo x i:ℝ)-quo y i|) ≤ d
    apply le_of_mul_le_mul_left (a := 2*R) _ (by positivity)
    calc
      _ ≤ _ := hsum
      _ ≤ d*(R+R) := mul_le_mul_of_nonneg_left (add_le_add hx' hy') hd
      _ = _ := by ring
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  calc
    _ ≤ ∑ _r ∈ P, largest a d := Finset.sum_le_sum fun r _ => hf r
    _ = _ := by simp [P,Fintype.card_piFinset,Int.card_Ico]

theorem normalized (ha : ∀ i, 0 < a i) (hd : 0 < d) (n : ℕ) (hn : 0 < n) :
    ((n:ℝ)/(n+k))^k * (2:ℝ)^k ≤ (k.factorial:ℝ)*
      (∏ i, (⌈(2*a i/d)*((n:ℝ)+k)⌉₊:ℝ)/((n:ℝ)+k))*(largest a d:ℝ) := by
  classical
  let R : ℝ := (n:ℝ)+k
  have hR : 0 < R := by dsimp [R]; positivity
  let w := fun i => ⌈(2*a i/d)*R⌉₊
  have hw (i) : 0 < w i := Nat.ceil_pos.mpr (mul_pos (div_pos (mul_pos (by norm_num) (ha i)) hd) hR)
  obtain ⟨Z,hcount,hZ⟩ := rawSites k n
  have hcap (i) : 2*R*a i ≤ d*w i := by
    have hh := Nat.le_ceil ((2*a i/d)*R)
    have hf : 2*R*a i = d*((2*a i/d)*R) := by field_simp
    rw [hf]
    apply mul_le_mul_of_nonneg_left hh hd.le
  have hz : ∀ z ∈ Z, (∑ i, |(z i:ℝ)|) ≤ R := by
    intro z h
    dsimp [R]
    exact_mod_cast hZ z h
  have h1 := average ha hd.le R hR w hw hcap Z hz
  have h2 := hcount.trans (Nat.mul_le_mul_left k.factorial h1)
  have h3 : (n:ℝ)^k*2^k ≤ (k.factorial:ℝ)*((∏ i, (w i:ℝ))*(largest a d:ℝ)) := by exact_mod_cast h2
  change ((n:ℝ)/R)^k * (2:ℝ)^k ≤ (k.factorial:ℝ)*(∏ i, (w i:ℝ)/R)*(largest a d:ℝ)
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,div_pow]
  field_simp [hR.ne']
  linarith only [h3]


theorem lower (ha : ∀ i, 0 < a i) (hd : 0 ≤ d) :
    d^k / ((k.factorial:ℝ)*∏ i, a i) ≤ (largest a d:ℝ) := by
  classical
  have hprod : 0 < ∏ i, a i := Finset.prod_pos fun i _ => ha i
  have hfac : 0 < (k.factorial:ℝ) := by positivity
  rcases hd.eq_or_lt with he | hd
  · subst d
    cases k with
    | zero =>
      have h1 := dominates ha (d := 0) le_rfl ({0} : Finset (Site 0)) (by simp [Admissible,weightedDist])
      simpa using (show (1:ℝ) ≤ (largest a 0:ℝ) by exact_mod_cast (show 1 ≤ _ by simpa using h1))
    | succ k => simp
  let r := fun n : ℕ => (n:ℝ)+k
  have hr : Tendsto r atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hrpos : ∀ᶠ n in atTop, 0 < r n := hr.eventually_gt_atTop 0
  have ht : Tendsto (fun n : ℕ => (n:ℝ)/r n) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1:ℝ))).sub (hr.const_div_atTop (k:ℝ))
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [hrpos] with n hn
    dsimp [r] at *
    field_simp
    ring
  have hu (i : Fin k) : Tendsto (fun n => (⌈(2*a i/d)*r n⌉₊:ℝ)/r n) atTop (𝓝 (2*a i/d)) :=
    (tendsto_nat_ceil_mul_div_atTop (div_nonneg (mul_nonneg (by norm_num) (ha i).le) hd.le)).comp hr
  have hv := (tendsto_finsetProd (s := (Finset.univ : Finset (Fin k))) fun i _ => hu i).const_mul (k.factorial:ℝ)
  have hz := le_of_tendsto_of_tendsto ((ht.pow k).mul_const ((2:ℝ)^k)) (hv.mul_const (largest a d:ℝ))
    ((eventually_gt_atTop 0).mono (fun n hn => normalized ha hd n hn))
  simp only [one_pow,one_mul,Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin] at hz
  apply (div_le_iff₀ (mul_pos hfac hprod)).mpr
  have hd' : 0 < d^k := pow_pos hd k
  have h2 : 0 < (2:ℝ)^k := by positivity
  have hz' : 2^k * d^k ≤ ((k.factorial:ℝ) * ((2:ℝ)^k * ∏ i, a i))*(largest a d:ℝ) := by
    apply (le_div_iff₀ hd').mp
    convert hz using 1 <;> ring
  apply le_of_mul_le_mul_left (a := (2:ℝ)^k) _ h2
  linarith only [hz']

end OMA.Aux440826

open OMA.Aux440826

theorem OMA.solution : type_of% @OMA.S_mo_440826.main := by
  intro k a ha
  let D : ℝ := (k.factorial:ℝ)*∏ i, a i
  let A : ℝ := ∑ i, a i
  have hD : 0 < D := mul_pos (by positivity) (Finset.prod_pos fun i _ => ha i)
  have hub (d) (hd : 0 ≤ d) : (largest a d:ℝ) ≤ (d+A)^k / D := by
    obtain ⟨w,_,hw,he⟩ := winner ha hd
    rw [← he]
    exact (le_div_iff₀ hD).mpr (upper k a ha d hd _ hw)
  constructor
  · intro d hd
    exact ⟨winner ha hd,dominates ha hd,lower ha hd,hub d hd⟩
  · have hu : Tendsto (fun d : ℝ => (1+A/d)^k / D) atTop (𝓝 (1/D)) := by
      simpa using (((tendsto_const_nhds (x := (1:ℝ))).add (tendsto_id.const_div_atTop A)).pow k).div_const D
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
      apply (le_div_iff₀ (pow_pos hd k)).mpr
      change 1/D*d^k ≤ (largest a d:ℝ)
      rw [one_div,mul_comm,← div_eq_mul_inv]
      exact lower ha hd.le
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
      calc
        _ ≤ (d+A)^k / D / d^k := div_le_div_of_nonneg_right (hub d hd.le) (pow_nonneg hd.le k)
        _ = _ := by
          rw [div_right_comm,← div_pow,add_div,div_self hd.ne']

