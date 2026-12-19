import OMAReductions.R_oeis_a401737_R1

/-! A finite-strip certificate for the two A401737 progressions.
The finite-window and mex certificate arguments adapt @masmt555's PR #128309.
The simultaneous diagonal and row test is from @NOELOO6's PR #143738.
-/

namespace A401737Strip

open OMA.S_oeis_a401737 OMA.R_oeis_a401737_R1

private def IsT (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ x y, T x y = sInf {c : ℕ | ¬∃ d : ℕ, 1 ≤ d ∧ d ≤ min x y ∧
    T (x-d) y = c ∧ T x (y-d) = c ∧ T (x-d) (y-d) = c}

private theorem as_mex {T : ℕ → ℕ → ℕ} (h : Good T) : IsT T := by
  intro x y
  have e := (h x y).csInf_eq
  simpa only [le_min_iff, and_assoc] using e.symm

lemma eq_column_from_windows {T : ℕ → ℕ → ℕ} (ht : IsT T) {y a b : ℕ}
    (ha : y≤a) (hb : y≤b) (h :
      ∀ d, 1≤d → d≤y → ∀ z≤y, T (a-d) z=T (b-d) z) :
    ∀ z≤y, T a z=T b z := by
  intro z
  induction z using Nat.strong_induction_on with
  | h z ih =>
    intro hz
    rw [ht a z,ht b z]
    congr 1
    ext c
    simp only [Set.mem_ofPred_eq]
    apply not_congr
    constructor <;> rintro ⟨d,hd,hm,e,f,g⟩
    · have dz : d≤z := le_trans hm (min_le_right _ _)
      have H := h d hd (by omega) z hz
      have H' := h d hd (by omega) (z-d) (by omega)
      have H'' := ih (z-d) (by omega) (by omega)
      exact ⟨d,hd,le_min (by omega) dz,H ▸ e,H'' ▸ f,H' ▸ g⟩
    · have dz : d≤z := le_trans hm (min_le_right _ _)
      have H := h d hd (by omega) z hz
      have H' := h d hd (by omega) (z-d) (by omega)
      have H'' := ih (z-d) (by omega) (by omega)
      exact ⟨d,hd,le_min (by omega) dz,H.symm ▸ e,H''.symm ▸ f,H'.symm ▸ g⟩

/-- Equal sliding windows determine the entire future of a finite strip. -/
private lemma equal_future {T : ℕ → ℕ → ℕ} (ht : IsT T) {y a b : ℕ}
    (start : ∀ t<y, ∀ z≤y, T (a+t) z = T (b+t) z) :
    ∀ t, ∀ z≤y, T (a+t) z=T (b+t) z := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases small : t<y
    · exact start t small
    · apply eq_column_from_windows ht (by omega) (by omega)
      intro d hd hd' z hz
      have eq := ih (t-d) (by omega) z hz
      convert eq using 2 <;> omega

/-- The noncomputable mex characterization determines a table from the two ordinary
greedy certificates: every smaller color is forbidden and the chosen color is allowed. -/
private theorem agrees_with_table {T : ℕ → ℕ → ℕ} (ht : IsT T) (A : ℕ → ℕ → ℕ) (M N : ℕ)
    (check : ∀ x<M, ∀ y<N,
      (∀ c<A x y, ∃ d, 0<d ∧ d ≤ min x y ∧ A (x-d) y=c ∧ A x (y-d)=c ∧ A (x-d) (y-d)=c) ∧
      (∀ d, 0<d → d ≤ min x y →
        ¬(A (x-d) y=A x y ∧ A x (y-d)=A x y ∧ A (x-d) (y-d)=A x y))) :
    ∀ x<M, ∀ y<N, T x y=A x y := by
  intro x hx y hy
  induction n : x+y using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    obtain ⟨low,ok⟩ := check x hx y hy
    have prev (d : ℕ) (hd : 0<d) (hm : d ≤ min x y) :
        T (x-d) y=A (x-d) y ∧ T x (y-d)=A x (y-d) ∧ T (x-d) (y-d)=A (x-d) (y-d) := by
      have := hm.trans (min_le_left _ _)
      have := hm.trans (min_le_right _ _)
      exact ⟨ih _ (by omega) _ (by omega) _ hy rfl,ih _ (by omega) _ hx _ (by omega) rfl,
        ih _ (by omega) _ (by omega) _ (by omega) rfl⟩
    apply le_antisymm
    · rw [ht x y]
      apply Nat.sInf_le
      rintro ⟨d,hd,hm,a,b,c⟩
      obtain ⟨p,q,r⟩ := prev d hd hm
      exact ok d hd hm ⟨p ▸ a,q ▸ b,r ▸ c⟩
    · by_contra! H
      obtain ⟨d,hd,hm,p,q,r⟩ := low _ H
      have legal : T x y ∈ {c : ℕ | ¬∃ j : ℕ, 1 ≤ j ∧ j ≤ min x y ∧
          T (x-j) y=c ∧ T x (y-j)=c ∧ T (x-j) (y-j)=c} := by
        rw [ht x y]
        apply Nat.sInf_mem
        refine ⟨(Finset.range (x+1)).sup (fun j => T (x-j) y)+1,?_⟩
        rintro ⟨j,hj,hm,e,_,_⟩
        have le := Finset.le_sup (f:=fun j => T (x-j) y)
          (Finset.mem_range.mpr (show j<x+1 by omega))
        omega
      obtain ⟨p₁,p₂,p₃⟩ := prev d hd hm
      exact legal ⟨d,hd,hm,p₁.trans p,p₂.trans q,p₃.trans r⟩

private lemma mask_bit (L : List ℕ) (s i : ℕ) :
    (L.foldl (· ||| ·) s).testBit i=true ↔ s.testBit i=true ∨ ∃ v∈L, v.testBit i=true := by
  induction L generalizing s with
  | nil => simp
  | cons a L ih =>
    rw [List.foldl_cons,ih]
    simp [Nat.testBit_or,or_assoc]

private lemma mask_iff (A : ℕ → ℕ → ℕ) (x y c : ℕ) :
    (((List.range (min x y)).map (fun i =>
    let d := i+1
    let c := A (x-d) y
    if A x (y-d)=c ∧ A (x-d) (y-d)=c then 2^c else 0)).foldl (· ||| ·) 0).testBit c=true ↔ ∃ d, 0<d ∧ d ≤ min x y ∧
      A (x-d) y=c ∧ A x (y-d)=c ∧ A (x-d) (y-d)=c := by
  rw [mask_bit]
  simp only [Nat.zero_testBit,Bool.false_eq_true,false_or,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨v,⟨i,hi,rfl⟩,hb⟩
    split at hb
    · rename_i ok
      rw [Nat.testBit_two_pow] at hb
      have hv := of_decide_eq_true hb
      exact ⟨i+1,by omega,by omega,hv,ok.1.trans hv,ok.2.trans hv⟩
    · simp at hb
  · rintro ⟨d,hd,hm,e,f,g⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    refine ⟨2^c,⟨i,by omega,?_⟩,Nat.testBit_two_pow_self⟩
    simp [e,f,g]

private lemma mask_cert (A : ℕ → ℕ → ℕ) (x y : ℕ) (H : let m := ((List.range (min x y)).map (fun i =>
    let d := i+1
    let c := A (x-d) y
    if A x (y-d)=c ∧ A (x-d) (y-d)=c then 2^c else 0)).foldl (· ||| ·) 0
      (!m.testBit (A x y) && (List.range (A x y)).all (fun i => m.testBit i))=true) :
      (∀ c<A x y, ∃ d, 0<d ∧ d ≤ min x y ∧ A (x-d) y=c ∧ A x (y-d)=c ∧ A (x-d) (y-d)=c) ∧
      (∀ d, 0<d → d ≤ min x y →
        ¬(A (x-d) y=A x y ∧ A x (y-d)=A x y ∧ A (x-d) (y-d)=A x y)) := by
  simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,List.mem_range] at H
  exact ⟨fun c hc => (mask_iff A x y c).mp (H.2 c hc),
    fun d hd hm bad => by
      have hit := (mask_iff A x y _).mpr ⟨d,hd,hm,bad⟩
      simp_all⟩

private def packed : Array Nat := #[
  0x0,
  0x101010101010101010101010101010,
  0x1001100110011001100110011001100,
  0x1102110211021102110211021102110,
  0x2110000121100001211000012110000,
  0x2211010222110102221101022211010,
  0x3221100232211002322110023221100,
  0x2212110322121103221211032212110,
  0x2121211000000001212121100000000,
  0x2322221101010103232222110101010,
  0x3212322110011002321232211001100,
  0x2333221211021104233322121102110,
  0x2243122131100002334312212110000,
  0x3433231222110103343323122211010,
  0x4332322232211003433232223221100,
  0x3223221323121104332423132212110,
  0x2121212121212110000000000000000,
  0x2422333322222211010101010101010,
  0x4213431232123221100110011001100,
  0x2334423323332212110211021102110,
  0x3324131333431221211000012110000,
  0x4333323344332213221101022211010,
  0x5323431454323222323110023221100,
  0x3443344443332313221211032212110,
  0x4234342413131321212121100000000,
  0x3434354432323312232222110101010,
  0x4444433343144322321232211001100,
  0x4555444333443213233322121102110,
  0x3465433423231222334312212110000,
  0x5645442433332412342323122211010,
  0x6534434354324223432232223221100,
  0x5524532432232314333423132212110,
  0x0,
  0x101010101010101010101010101010,
  0x1001100110011001100110011001100,
  0x1102110211021102110211021102110,
  0x3110000121100001211000012110000,
  0x2211010222110103221101022211010,
  0x3231100232211002323110023221100,
  0x2312110322121103221211032212110,
  0x2121211000000001212121100000000,
  0x2322221101010102232222110101010,
  0x3212322110011002321232211001100,
  0x2343221211021103233322121102110,
  0x2243122131100002334312212110000,
  0x3433231222110102342323122211010,
  0x4332323232311003432232223221100,
  0x3223221323121104333423132212110,
  0x2121212121212110000000000000000,
  0x2422332222222211010101010101010,
  0x4213431232123221100110011001100,
  0x3224333323332212110211021102110,
  0x2324131333431221211000012110000,
  0x3433423344332213221101022211010,
  0x5343431454323222323110023221100,
  0x4234344443232313221211032212110,
  0x4233442413131321212121100000000,
  0x3444354432223312232222110101010,
  0x5454433343144322321232211001100,
  0x3445444333243213233322121102110,
  0x2534433423231222334312212110000,
  0x5535442433232412342323122211010,
  0x6454542353324223432232223221100,
  0x5224332432332314333423132212110,
  0x0,
  0x101010101010101010101010101010,
  0x1001100110011001100110011001100,
  0x1102110211021102110211021102110,
  0x3110000121100001211000012110000,
  0x2211010222110103221101022211010,
  0x3231100232311002323110023221100,
  0x2312110322121103221211032212110,
  0x2121211000000001212121100000000,
  0x2322221101010102232222110101010,
  0x3212322110011002321232211001100,
  0x2343221211021103233322121102110,
  0x4243122131100002334312212110000,
  0x3423231222110102342323122211010,
  0x4322323232211003432232223221100,
  0x3333221323121104333423132212110,
  0x2121212121212110000000000000000,
  0x2422332322222211010101010101010,
  0x4213431232123221100110011001100,
  0x2234343323332212110211021102110,
  0x3324131333431221211000012110000,
  0x3433423344232213221101022211010,
  0x5343441354223222323110023221100,
  0x4434334443332313221211032212110,
  0x4233442413131321212121100000000,
  0x3234544432323312232222110101010,
  0x5444433343144322321232211001100,
  0x4435553433443213233322121102110,
  0x2554433423231222334312212110000,
  0x5545442433332412342323122211010,
  0x6443432354324223432232223221100,
  0x5244352432232314333423132212110,
  0x0,
  0x101010101010101010101010101010,
  0x1001100110011001100110011001100,
  0x1102110211021102110211021102110,
  0x3110000121100001211000012110000,
  0x2211010222110103221101022211010,
  0x3231100232311002323110023221100,
  0x2312110322121103221211032212110,
  0x2121211000000001212121100000000,
  0x2322221101010102232222110101010,
  0x3212322110011002321232211001100,
  0x2343221211021103233322121102110,
  0x2244122131100002334312212110000,
  0x3423231222110102342323122211010,
  0x4322323232311003432232223221100,
  0x3233221323121104333423132212110,
  0x2121212121212110000000000000000,
  0x2422332222222211010101010101010,
  0x4213431232123221100110011001100,
  0x2234333323332212110211021102110,
  0x3324131333431221211000012110000,
  0x3423423344232213221101022211010,
  0x5343441354223222323110023221100,
  0x3434344443332313221211032212110,
  0x4233442413131321212121100000000,
  0x3544354432223312232222110101010,
  0x4454433343144322321232211001100,
  0x4545543433343213233322121102110,
  0x2554433423231222334312212110000,
  0x5645452433232412342323122211010,
  0x6454442353224223432232223221100,
  0x5244332432332314333423132212110,
  0x0,
  0x101010101010101010101010101010,
  0x1001100110011001100110011001100,
  0x1102110211021102110211021102110,
  0x3110000121100001211000012110000,
  0x2211010222110103221101022211010,
  0x3231100232311002323110023221100,
  0x2312110322121103221211032212110,
  0x2121211000000001212121100000000,
  0x2322221101010102232222110101010,
  0x3212322110011002321232211001100,
  0x2333221211021103233322121102110,
  0x2243122131100002334312212110000,
  0x3423231222110102342323122211010,
  0x4322323232311003432232223221100,
  0x3233221323121104333423132212110,
  0x2121212121212110000000000000000,
  0x2422332222222211010101010101010,
  0x4213431232123221100110011001100,
  0x2234333323332212110211021102110,
  0x3324131333431221211000012110000,
  0x3423423344232213221101022211010,
  0x5343441354223222323110023221100,
  0x3434344443332313221211032212110,
  0x4233442413131321212121100000000,
  0x3544354432223312232222110101010,
  0x4454433343144322321232211001100,
  0x4545543433343213233322121102110,
  0x2554433423231222334312212110000,
  0x5645452433232412342323122211010,
  0x6454442353224223432232223221100,
  0x5244332432332314333423132212110,
  0x0,
  0x101010101010101010101010101010,
  0x1001100110011001100110011001100,
  0x1102110211021102110211021102110,
  0x3110000121100001211000012110000,
  0x2211010222110103221101022211010,
  0x3231100232311002323110023221100,
  0x2312110322121103221211032212110,
  0x2121211000000001212121100000000,
  0x2322221101010102232222110101010,
  0x3212322110011002321232211001100,
]

private def grid (x y : Nat) : Nat :=
  ((packed[x]?.getD 0) >>> (4*y)) % 16

private def checkCell (x y : Nat) : Bool :=
  let m := ((List.range (min x y)).map (fun i =>
    let d := i+1
    let c := grid (x-d) y
    if grid x (y-d)=c ∧ grid (x-d) (y-d)=c then 2^c else 0)).foldl (· ||| ·) 0
  !m.testBit (grid x y) && (List.range (grid x y)).all (fun i => m.testBit i)

private def checkColumns (start count : Nat) : Bool :=
  (List.range' start count).all (fun x => (List.range 31).all (checkCell x))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem batches (b : Nat) (hb : b < 11) :
    checkColumns (16*b) (min 16 (171-16*b)) = true := by
  interval_cases b <;> decide +kernel

private theorem cells (x y : Nat) (hx : x < 171) (hy : y < 31) : checkCell x y = true := by
  let b := x / 16
  have hd : x % 16 + 16*b = x := Nat.mod_add_div x 16
  have hm : x % 16 < 16 := Nat.mod_lt _ (by decide)
  have hc := batches b (by omega)
  have member : x ∈ List.range' (16*b) (min 16 (171-16*b)) := by
    rw [List.mem_range']
    exact ⟨x%16, by omega, by omega⟩
  exact List.all_eq_true.mp (List.all_eq_true.mp hc x member) y (List.mem_range.mpr hy)

private theorem checkedGrid {T : Nat → Nat → Nat} (h : Good T) :
    ∀ x < 171, ∀ y < 31, T x y = grid x y :=
  agrees_with_table (as_mex h) grid 171 31
    (fun x hx y hy => mask_cert grid x y (cells x y hx hy))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem windows :
    (List.range 30).all (fun i =>
      (List.range 31).all (fun j => grid (109+i) j == grid (141+i) j)) = true := by
  decide +kernel

private theorem periodic {T : Nat → Nat → Nat} (h : Good T) (x y : Nat)
    (hx : 109 ≤ x) (hy : y ≤ 30) : T x y = T (x+32) y := by
  have stable := equal_future (as_mex h) (a := 109) (b := 141) (y := 30)
    (fun i hi j hj => by
      rw [checkedGrid h _ (by omega) _ (by omega), checkedGrid h _ (by omega) _ (by omega)]
      have w := List.all_eq_true.mp (List.all_eq_true.mp windows i (List.mem_range.mpr hi))
        j (List.mem_range.mpr (by omega))
      simpa using w)
  have eq := stable (x-109) y hy
  convert eq using 2 <;> omega

private theorem periodicMul {T : Nat → Nat → Nat} (h : Good T) (x y k : Nat)
    (hx : 109 ≤ x) (hy : y ≤ 30) : T (x+32*k) y = T x y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show x+32*(k+1)=x+32*k+32 by omega, ← periodic h _ _ (by omega) hy]
    exact ih

private def witness29 (c : Nat) : Nat := #[0,1,5,11,13,25,29][c]?.getD 0
private def witness30 (c : Nat) : Nat := #[0,2,5,6,14,22,30][c]?.getD 0

private theorem witnesses29 (c : Nat) (hc : c < 7) :
    witness29 c ≤ 30 ∧ grid (witness29 c) (witness29 c) = c ∧ grid 125 (witness29 c) = c := by
  interval_cases c <;> decide +kernel

private theorem witnesses30 (c : Nat) (hc : c < 7) :
    witness30 c ≤ 30 ∧ grid (witness30 c) (witness30 c) = c ∧ grid 126 (witness30 c) = c := by
  interval_cases c <;> decide +kernel

private theorem progression {T : Nat → Nat → Nat} (h : Good T) (n r : Nat)
    (hn : 110 ≤ n) (hr : n % 32 + 96 = r)
    (samples : ∀ c < 7, ∃ y ≤ 30, grid y y = c ∧ grid r y = c)
    (lo : 109 ≤ r) (hi : r < 171) : 7 ≤ T n n := by
  apply (matching_iff h n 7).mpr
  intro c hc
  obtain ⟨y, hy, diag, row⟩ := samples c hc
  refine ⟨y, by omega, (checkedGrid h y (by omega) y (by omega)).trans diag, ?_⟩
  have hnform : n = r + 32*(n/32-3) := by omega
  calc
    T n y = T (r+32*(n/32-3)) y := congrArg (fun x => T x y) hnform
    _ = T r y := periodicMul h r y _ lo hy
    _ = grid r y := checkedGrid h r hi y (by omega)
    _ = c := row

end A401737Strip

theorem OMA.solution : OMA.R_oeis_a401737_R1.H1 := by
  intro T h n hn residues
  rcases residues with h29 | h30
  · exact A401737Strip.progression h n 125 hn (by omega)
      (fun c hc => ⟨A401737Strip.witness29 c, A401737Strip.witnesses29 c hc⟩) (by decide) (by decide)
  · exact A401737Strip.progression h n 126 hn (by omega)
      (fun c hc => ⟨A401737Strip.witness30 c, A401737Strip.witnesses30 c hc⟩) (by decide) (by decide)
