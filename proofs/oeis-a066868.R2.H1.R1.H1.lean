import OMAReductions.R_oeis_a066868_R2_H1_R1

-- Step oeis-a066868.R2.H1.R1.H1
-- Credit: @k-karthik-pai

/- For each residue modulo 210 we exhibit five admissible translates.
For every triple, the gcd of the differences divides 210 cubed. Thus no
prime can divide three of them, and two primes cannot cover all five. -/
open OMA.S_oeis_a066868 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076376ebd09e3504c2f18f81a4149753492e4437/reductions/oeis-a066868.R2.lean
-- Reuse the enumeration argument of PRs #250611 and #211780, extending it to forty terms.
-- Below 46² a composite has a prime divisor at most 45.
private def primeCheck (m : ℕ) : Bool :=
  if 45 < m ∧ m < 2116 then decide (m.Coprime (Nat.factorial 45)) else decide m.Prime

private theorem primeCheck_iff (m : ℕ) : primeCheck m = true ↔ m.Prime := by
  unfold primeCheck
  split
  · rename_i h
    rw [decide_eq_true_eq]
    refine ⟨fun hc => ?_, fun hp => hp.coprime_factorial_of_lt h.1⟩
    have hm := (Nat.coprime_factorial_iff (by omega : m ≠ 1)).mp hc
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < m) hn
    have := Nat.pow_le_pow_left (show 46 ≤ m.minFac by omega) 2
    omega
  · simp only [decide_eq_true_eq]

private theorem safePredicate :
    IsSafePrime = (fun q : ℕ => q % 2 = 1 ∧ primeCheck ((q-1)/2) = true ∧ primeCheck q = true) := by
  funext q
  apply propext
  simp only [primeCheck_iff]
  constructor
  · rintro ⟨hp,r,hr,rfl⟩
    exact ⟨by omega, by rwa [show (2*r+1-1)/2=r by omega], hp⟩
  · rintro ⟨ho,hr,hq⟩
    exact ⟨hq,_,hr,by omega⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem enumeratePrefix (P : ℕ → Prop) [DecidablePred P]
    (heq : IsSafePrime = P) (xs : List ℕ) :
    let scan := fun (l : List ℕ) => l.foldr (fun q rest lo =>
      decide (lo ≤ q ∧ P q ∧ Nat.count (fun t => P (lo+t)) (q-lo) = 0) && rest (q+1))
      (fun _ : ℕ => true)
    scan xs 0 = true →
    ∀ k ≤ xs.length, ∑ i ∈ range k, Nat.nth IsSafePrime i = (xs.take k).sum := by
  intro scan verified
  rw [heq]
  have aux (l : List ℕ) (lo j : ℕ) (hc : Nat.count P lo=j) (hv : scan l lo=true) :
      ∀ k ≤ l.length, ∑ i ∈ range k, Nat.nth P (j+i) = (l.take k).sum := by
    induction l generalizing lo j with
    | nil => intro k hk; simp_all
    | cons x l ih =>
      change (_ && scan l (x+1))=true at hv
      rw [Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨hle,hx,hzero⟩,ht⟩ := hv
      have cx : Nat.count P x=j := by
        have hg := Nat.count_add P lo (x-lo)
        rw [show lo+(x-lo)=x by omega,hzero,hc,add_zero] at hg
        exact hg
      have nx : Nat.nth P j=x := cx ▸ Nat.nth_count hx
      have cnext : Nat.count P (x+1)=j+1 := by rw [Nat.count_succ,if_pos hx,cx]
      intro k hk; cases k with
      | zero => simp
      | succ k =>
        rw [Finset.sum_range_succ']
        simp only [List.take_succ_cons,List.sum_cons,Nat.add_zero,nx]
        rw [add_comm]
        congr 1
        simpa only [Nat.add_assoc,Nat.add_comm 1] using ih (x+1) (j+1) cnext ht k (by simpa using hk)
  simpa only [Nat.zero_add] using aux xs 0 0 (Nat.count_zero P) verified

private def safeList : List ℕ := [
    5, 7, 11, 23, 47, 59, 83, 107, 167, 179, 227, 263, 347, 359, 383, 467, 479, 503, 563, 587,
    719, 839, 863, 887, 983, 1019, 1187, 1283, 1307, 1319, 1367, 1439, 1487, 1523, 1619, 1823,
    1907, 2027, 2039, 2063]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem firstForty : ∀ k ≤ 40, ∑ i ∈ range k, Nat.nth IsSafePrime i =
    (safeList.take k).sum := by
  exact enumeratePrefix _ safePredicate safeList (by decide +kernel)

/- The length cannot be reduced to 39. Only indices 2, 8, 10, 20 and 26
pass the wheel below 40. The two extra primes account for all five. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem OMA.safePrimeWindowSharp :
    Nat.Prime 11 ∧ Nat.Prime 2089 ∧ ∀ k : ℕ, 1 ≤ k → k < 40 →
      ¬ (2654431 + ∑ i ∈ range k, Nat.nth IsSafePrime i).Coprime (210*11*2089) := by
  refine ⟨by decide, by decide, ?_⟩
  have test : ((List.range 40).all fun k =>
      decide (1 ≤ k → ¬ (2654431 + (safeList.take k).sum).Coprime (210*11*2089))) = true := by
    decide +kernel
  intro k hk hlt
  rw [firstForty k hlt.le]
  have h := List.all_eq_true.mp test k (List.mem_range.mpr hlt)
  rw [decide_eq_true_eq] at h
  exact h hk

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem monochromaticTriple (f : Fin 5 → Bool) :
    ∃ i j k : Fin 5, i < j ∧ j < k ∧ f i = f j ∧ f i = f k := by
  have finite : ∀ a b c d e : Bool,
      (a = b ∧ a = c) ∨
      (a = b ∧ a = d) ∨
      (a = b ∧ a = e) ∨
      (a = c ∧ a = d) ∨
      (a = c ∧ a = e) ∨
      (a = d ∧ a = e) ∨
      (b = c ∧ b = d) ∨
      (b = c ∧ b = e) ∨
      (b = d ∧ b = e) ∨
      (c = d ∧ c = e) := by decide +kernel
  rcases finite (f 0) (f 1) (f 2) (f 3) (f 4) with
      h | h | h | h | h | h | h | h | h | h
  · exact ⟨0, 1, 2, by decide, by decide, h⟩
  · exact ⟨0, 1, 3, by decide, by decide, h⟩
  · exact ⟨0, 1, 4, by decide, by decide, h⟩
  · exact ⟨0, 2, 3, by decide, by decide, h⟩
  · exact ⟨0, 2, 4, by decide, by decide, h⟩
  · exact ⟨0, 3, 4, by decide, by decide, h⟩
  · exact ⟨1, 2, 3, by decide, by decide, h⟩
  · exact ⟨1, 2, 4, by decide, by decide, h⟩
  · exact ⟨1, 3, 4, by decide, by decide, h⟩
  · exact ⟨2, 3, 4, by decide, by decide, h⟩

private theorem excludeTriple {n x y z r : ℕ} (hr : r.Prime)
    (h : (n+x).Coprime 210) (hd : (y-x).gcd (z-x) ∣ 210^3)
    (hx : r ∣ n+x) (hy : r ∣ n+y) (hz : r ∣ n+z) : False := by
  have dy : r ∣ y-x := by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hy hx
  have dz : r ∣ z-x := by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hz hx
  have h210 : r ∣ 210 := hr.dvd_of_dvd_pow ((Nat.dvd_gcd dy dz).trans hd)
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨r,hr,hx,h210⟩) h

-- The five 1-based prefix lengths for each residue, in successive six-bit fields.
private def choices : Array ℕ := #[
    424473155, 441491714, 595948879, 408494858, 288666053, 305693058, 255094977, 272138498,
    186929345, 612958986, 595424325, 340296066, 255103425, 442040964, 186929345, 271622532,
    423940549, 305693058, 220491969, 373350914, 389845315, 305176964, 425538247, 542188428,
    255103169, 271089922, 391451329, 373883268, 322220485, 507036034, 459617219, 676372994,
    391426625, 475603972, 288666053, 305693058, 459567297, 474014212, 186929345, 373342854,
    595432913, 508068226, 255103425, 339796612, 391442755, 373867142, 288666053, 305693058,
    220491969, 373334530, 661950787, 575193732, 425538379, 407970700, 255103425, 271089922,
    355225793, 475595140, 491049413, 507019650, 424473155, 475037954, 391426625, 306233988,
    390377925, 340321032, 356307137, 272138498, 356823617, 373342854, 630052037, 508608898,
    357364551, 442057610, 186929345, 373883268, 288666053, 305693058, 321155265, 541123208,
    389845315, 305176964, 526701255, 612467852, 220491969, 339779842, 391442755, 610362502,
    288666053, 507019650, 525136451, 338198786, 559723073, 306233988, 390386373, 305693058,
    356307393, 373326082, 186929345, 373342854, 595424325, 340296066, 255103425, 441516932,
    186929345, 271622532, 390377925, 609297288, 322212033, 373334530, 593302473, 305176964,
    424465095, 543245196, 322752963, 374383106, 288116929, 373883268, 288666053, 507019650,
    526725699, 475046404, 391426625, 306233988, 423940807, 508068226, 255094977, 339796226,
    458559811, 408470150, 595424325, 340296066, 255103425, 339796612, 186929345, 306233988,
    390386373, 305693058, 355766721, 373334530, 490508611, 472949124, 526725959, 407970700,
    220491969, 272138498, 288116929, 373883268, 491041221, 612426504, 424473155, 338198786,
    391426625, 306233988, 322220485, 339263874, 356307395, 374399490, 186929345, 576807942,
    595424325, 340296066, 424448449, 339796612, 186929345, 271622532, 423940807, 508068226,
    220491969, 542704258, 459075907, 508084870, 424465095, 442582158, 220491969, 271089922,
    288116929, 611394564, 491049669, 507019650, 628986825, 472416514, 592753217, 373342852,
    423940549, 305693058, 255094977, 272138498, 186929345, 373342854, 628978757, 542188296,
    322753089, 339796612, 356823617, 271622532, 422883781, 407953794, 357355971, 643342850,
    389845315, 510730628, 525128391, 407970700, 321155265, 272146948, 288116929, 373883268,
    524604103, 544768386]

private def idx (a i : ℕ) : ℕ := (choices[a]! >>> (6*i)) % 64
private def valAt (a i : ℕ) : ℕ := (safeList.take (idx a i)).sum

private def rowOK (a : ℕ) : Bool :=
  (List.range 5).all fun k =>
    decide (1 ≤ idx a k ∧ idx a k ≤ 40 ∧ (a + valAt a k).Coprime 210) &&
    ((List.range k).all fun j => (List.range j).all fun i =>
      decide ((valAt a j - valAt a i).gcd (valAt a k - valAt a i) ∣ 210^3))

-- Check ten rows at a time to keep kernel reduction bounded.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem certificate (a : ℕ) (ha : a < 210) : rowOK a = true := by
  have blocks : ∀ b : Fin 21, ((List.range 10).all fun u => rowOK (b.val * 10 + u)) = true := by
    intro b
    fin_cases b <;> decide +kernel
  have h := List.all_eq_true.mp (blocks ⟨a / 10, by omega⟩) (a % 10)
    (List.mem_range.mpr (Nat.mod_lt a (by decide)))
  change rowOK (a / 10 * 10 + a % 10) = true at h
  rwa [show a / 10 * 10 + a % 10 = a by omega] at h

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_oeis_a066868_R2_H1_R1.H1 := by
  intro n p q hp hq
  let a := n % 210
  have ha : a < 210 := Nat.mod_lt _ (by decide)
  have row := certificate a ha
  unfold rowOK at row
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at row
  have wheel (i : Fin 5) : (n + valAt a i.val).Coprime 210 := by
    have h := (row i.val i.isLt).1.2.2
    change Nat.gcd _ 210 = 1 at h ⊢
    rw [Nat.gcd_comm, Nat.gcd_rec 210 (n + valAt a i.val)]
    rw [Nat.gcd_comm, Nat.gcd_rec 210 (a + valAt a i.val)] at h
    simpa only [a, Nat.add_mod, Nat.mod_mod] using h
  by_contra! bad
  let color := fun i : Fin 5 => decide (p ∣ n + valAt a i.val)
  let r := fun b : Bool => if b then p else q
  have prime (b : Bool) : (r b).Prime := by cases b <;> simp [r,hp,hq]
  have hit (i : Fin 5) : r (color i) ∣ n + valAt a i.val := by
    by_cases h : p ∣ n + valAt a i.val
    · simp [r,color,h]
    have hq' : q ∣ n + valAt a i.val := by
      by_contra hn
      obtain ⟨lo,hi,_⟩ := (row i.val i.isLt).1
      apply bad (idx a i.val) lo hi
      rw [firstForty _ hi]
      exact Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr
        ⟨wheel i, (hp.coprime_iff_not_dvd.mpr h).symm⟩, (hq.coprime_iff_not_dvd.mpr hn).symm⟩
    simp [r,color,h,hq']
  obtain ⟨i,j,k,hij,hjk,h₁,h₂⟩ := monochromaticTriple color
  have delta := (row k.val k.isLt).2 j.val hjk i.val hij
  exact excludeTriple (prime (color i)) (wheel i) delta (hit i)
    (by rw [h₁]; exact hit j) (by rw [h₂]; exact hit k)
