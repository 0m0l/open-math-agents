import OMAStatements.S_oeis_a355971

/-!
# Consecutive-prime cross-ratio numerators 2 through 64

Check the four primes and all three intervening gaps, then calculate the
numerator in ℚ, using the exact upstream cross-ratio convention.
Source: https://oeis.org/A355971
Credit: @kimihiro64
-/

namespace OMA.R_oeis_a355971_R1

open OMA.S_oeis_a355971

private def gap (u v : ℕ) : Prop :=
  ∀ i : Fin (v-u-1), ¬ Nat.Prime (u+1+i.val)

private instance (u v : ℕ) : Decidable (gap u v) := by
  unfold gap
  infer_instance

private theorem gap_factors {u v : ℕ} (factors : List (ℕ × ℕ))
    (h : ∀ i : Fin (v-u-1), let q := factors[i.val]!
      1 < q.1 ∧ q.1 < u+1+i.val ∧ q.1 * q.2 = u+1+i.val) :
    gap u v := by
  intro i hp
  obtain ⟨h1,h2,he⟩ := h i
  have hd : (factors[i.val]!).1 ∣ u+1+i.val := ⟨(factors[i.val]!).2, he.symm⟩
  rcases (Nat.dvd_prime hp).mp hd with eq | eq <;> omega

private theorem next_prime {u v k : ℕ} (h : Nat.nth Nat.Prime k = u)
    (hp : v.Prime) (hlt : u < v) (hg : gap u v) :
    Nat.nth Nat.Prime (k+1) = v := by
  have hi : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have ha : u < Nat.nth Nat.Prime (k+1) := by
    rw [← h]
    exact (Nat.nth_lt_nth hi).mpr (by omega)
  have hb : Nat.nth Nat.Prime (k+1) ≤ v := by
    by_contra! no
    have bb := Nat.le_nth_of_lt_nth_succ no hp
    omega
  by_contra! ne
  let z := Nat.nth Nat.Prime (k+1)
  have hz : z.Prime := Nat.nth_mem_of_infinite hi _
  have hd : z < v := lt_of_le_of_ne hb ne
  let i : Fin (v-u-1) := ⟨z-u-1,by dsimp [z]; omega⟩
  have he : u+1+i.val = z := by dsimp [i,z]; omega
  exact hg i (he.symm ▸ hz)

private theorem witness (u v w z : ℕ) (m : ℤ)
    (hu : u.Prime) (hv : v.Prime) (hw : w.Prime) (hz : z.Prime)
    (huv : u < v) (hvw : v < w) (hwz : w < z)
    (g1 : gap u v) (g2 : gap v w) (g3 : gap w z)
    (hc : ((((u : ℚ)-w)/((u : ℚ)-z))*(((v : ℚ)-z)/((v : ℚ)-w))).num = m) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  let k := Nat.count Nat.Prime u
  have q0 : Nat.nth Nat.Prime k = u := Nat.nth_count hu
  have q1 := next_prime q0 hv huv g1
  have q2 := next_prime q1 hw hvw g2
  have q3 := next_prime q2 hz hwz g3
  have h0 : p (k+1) = (u : ℚ) := by simpa [p] using congrArg (fun n : ℕ => (n : ℚ)) q0
  have h1 : p (k+1+1) = (v : ℚ) := by simpa [p] using congrArg (fun n : ℕ => (n : ℚ)) q1
  have h2 : p (k+1+2) = (w : ℚ) := by simpa [p] using congrArg (fun n : ℕ => (n : ℚ)) q2
  have h3 : p (k+1+3) = (z : ℚ) := by simpa [p] using congrArg (fun n : ℕ => (n : ℚ)) q3
  exact ⟨k+1, by omega, by simpa only [a,cr,h0,h1,h2,h3] using hc⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem window2 (m : ℤ) (hlo : 2 ≤ m) (hhi : m ≤ 9) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  interval_cases m
  · exact witness 67 71 73 79 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,34),(3,23),(2,35)] (by decide +kernel))
      (gap_factors [(2,36)] (by decide +kernel))
      (gap_factors [(2,37),(3,25),(2,38),(7,11),(2,39)] (by decide +kernel)) (by decide +kernel)
  · exact witness 3 5 7 11 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,2)] (by decide +kernel))
      (gap_factors [(2,3)] (by decide +kernel))
      (gap_factors [(2,4),(3,3),(2,5)] (by decide +kernel)) (by decide +kernel)
  · exact witness 211 223 227 229 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,106),(3,71),(2,107),(5,43),(2,108),(7,31),(2,109),(3,73),(2,110),(13,17),(2,111)] (by decide +kernel))
      (gap_factors [(2,112),(3,75),(2,113)] (by decide +kernel))
      (gap_factors [(2,114)] (by decide +kernel)) (by decide +kernel)
  · exact witness 17 19 23 29 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,9)] (by decide +kernel))
      (gap_factors [(2,10),(3,7),(2,11)] (by decide +kernel))
      (gap_factors [(2,12),(5,5),(2,13),(3,9),(2,14)] (by decide +kernel)) (by decide +kernel)
  · exact witness 2 3 5 7 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [] (by decide +kernel))
      (gap_factors [(2,2)] (by decide +kernel))
      (gap_factors [(2,3)] (by decide +kernel)) (by decide +kernel)
  · exact witness 83 89 97 101 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,42),(5,17),(2,43),(3,29),(2,44)] (by decide +kernel))
      (gap_factors [(2,45),(7,13),(2,46),(3,31),(2,47),(5,19),(2,48)] (by decide +kernel))
      (gap_factors [(2,49),(3,33),(2,50)] (by decide +kernel)) (by decide +kernel)
  · exact witness 47 53 59 61 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,24),(7,7),(2,25),(3,17),(2,26)] (by decide +kernel))
      (gap_factors [(2,27),(5,11),(2,28),(3,19),(2,29)] (by decide +kernel))
      (gap_factors [(2,30)] (by decide +kernel)) (by decide +kernel)
  · exact witness 5 7 11 13 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,3)] (by decide +kernel))
      (gap_factors [(2,4),(3,3),(2,5)] (by decide +kernel))
      (gap_factors [(2,6)] (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem window10 (m : ℤ) (hlo : 10 ≤ m) (hhi : m ≤ 17) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  interval_cases m
  · exact witness 19 23 29 31 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,10),(3,7),(2,11)] (by decide +kernel))
      (gap_factors [(2,12),(5,5),(2,13),(3,9),(2,14)] (by decide +kernel))
      (gap_factors [(2,15)] (by decide +kernel)) (by decide +kernel)
  · exact witness 619 631 641 643 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,310),(3,207),(2,311),(7,89),(2,312),(5,125),(2,313),(3,209),(2,314),(17,37),(2,315)] (by decide +kernel))
      (gap_factors [(2,316),(3,211),(2,317),(5,127),(2,318),(7,91),(2,319),(3,213),(2,320)] (by decide +kernel))
      (gap_factors [(2,321)] (by decide +kernel)) (by decide +kernel)
  · exact witness 991 997 1009 1013 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,496),(3,331),(2,497),(5,199),(2,498)] (by decide +kernel))
      (gap_factors [(2,499),(3,333),(2,500),(7,143),(2,501),(17,59),(2,502),(3,335),(2,503),(19,53),(2,504)] (by decide +kernel))
      (gap_factors [(2,505),(3,337),(2,506)] (by decide +kernel)) (by decide +kernel)
  · exact witness 1627 1637 1657 1663 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,814),(3,543),(2,815),(7,233),(2,816),(23,71),(2,817),(3,545),(2,818)] (by decide +kernel))
      (gap_factors [
        (2,819), (11,149), (2,820), (3,547), (2,821), (31,53), (2,822), (5,329),
        (2,823), (3,549), (2,824), (17,97), (2,825), (13,127), (2,826), (3,551),
        (2,827), (5,331), (2,828)] (by decide +kernel))
      (gap_factors [(2,829),(3,553),(2,830),(11,151),(2,831)] (by decide +kernel)) (by decide +kernel)
  · exact witness 197 199 211 223 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,99)] (by decide +kernel))
      (gap_factors [(2,100),(3,67),(2,101),(7,29),(2,102),(5,41),(2,103),(3,69),(2,104),(11,19),(2,105)] (by decide +kernel))
      (gap_factors [(2,106),(3,71),(2,107),(5,43),(2,108),(7,31),(2,109),(3,73),(2,110),(13,17),(2,111)] (by decide +kernel)) (by decide +kernel)
  · exact witness 113 127 131 137 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,57),(5,23),(2,58),(3,39),(2,59),(7,17),(2,60),(11,11),(2,61),(3,41),(2,62),(5,25),(2,63)] (by decide +kernel))
      (gap_factors [(2,64),(3,43),(2,65)] (by decide +kernel))
      (gap_factors [(2,66),(7,19),(2,67),(3,45),(2,68)] (by decide +kernel)) (by decide +kernel)
  · exact witness 23 29 31 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,12),(5,5),(2,13),(3,9),(2,14)] (by decide +kernel))
      (gap_factors [(2,15)] (by decide +kernel))
      (gap_factors [(2,16),(3,11),(2,17),(5,7),(2,18)] (by decide +kernel)) (by decide +kernel)
  · exact witness 4597 4603 4621 4637 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,2299),(3,1533),(2,2300),(43,107),(2,2301)] (by decide +kernel))
      (gap_factors [
        (2,2302), (3,1535), (2,2303), (17,271), (2,2304), (11,419), (2,2305), (3,1537),
        (2,2306), (7,659), (2,2307), (5,923), (2,2308), (3,1539), (2,2309), (31,149),
        (2,2310)] (by decide +kernel))
      (gap_factors [
        (2,2311), (3,1541), (2,2312), (5,925), (2,2313), (7,661), (2,2314), (3,1543),
        (2,2315), (11,421), (2,2316), (41,113), (2,2317), (3,1545), (2,2318)] (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem window18 (m : ℤ) (hlo : 18 ≤ m) (hhi : m ≤ 25) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  interval_cases m
  · exact witness 881 883 887 907 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,441)] (by decide +kernel))
      (gap_factors [(2,442),(3,295),(2,443)] (by decide +kernel))
      (gap_factors [
        (2,444), (7,127), (2,445), (3,297), (2,446), (19,47), (2,447), (5,179),
        (2,448), (3,299), (2,449), (29,31), (2,450), (17,53), (2,451), (3,301),
        (2,452), (5,181), (2,453)] (by decide +kernel)) (by decide +kernel)
  · exact witness 4289 4297 4327 4337 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,2145),(7,613),(2,2146),(3,1431),(2,2147),(5,859),(2,2148)] (by decide +kernel))
      (gap_factors [
        (2,2149), (3,1433), (2,2150), (11,391), (2,2151), (13,331), (2,2152), (3,1435),
        (2,2153), (59,73), (2,2154), (31,139), (2,2155), (3,1437), (2,2156), (19,227),
        (2,2157), (5,863), (2,2158), (3,1439), (2,2159), (7,617), (2,2160), (29,149),
        (2,2161), (3,1441), (2,2162), (5,865), (2,2163)] (by decide +kernel))
      (gap_factors [(2,2164),(3,1443),(2,2165),(61,71),(2,2166),(7,619),(2,2167),(3,1445),(2,2168)] (by decide +kernel)) (by decide +kernel)
  · exact witness 661 673 677 683 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,331),(3,221),(2,332),(5,133),(2,333),(23,29),(2,334),(3,223),(2,335),(11,61),(2,336)] (by decide +kernel))
      (gap_factors [(2,337),(3,225),(2,338)] (by decide +kernel))
      (gap_factors [(2,339),(7,97),(2,340),(3,227),(2,341)] (by decide +kernel)) (by decide +kernel)
  · exact witness 503 509 521 523 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,252),(5,101),(2,253),(3,169),(2,254)] (by decide +kernel))
      (gap_factors [(2,255),(7,73),(2,256),(3,171),(2,257),(5,103),(2,258),(11,47),(2,259),(3,173),(2,260)] (by decide +kernel))
      (gap_factors [(2,261)] (by decide +kernel)) (by decide +kernel)
  · exact witness 773 787 797 809 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [
        (2,387), (5,155), (2,388), (3,259), (2,389), (19,41), (2,390), (11,71),
        (2,391), (3,261), (2,392), (5,157), (2,393)] (by decide +kernel))
      (gap_factors [(2,394),(3,263),(2,395),(7,113),(2,396),(13,61),(2,397),(3,265),(2,398)] (by decide +kernel))
      (gap_factors [(2,399),(17,47),(2,400),(3,267),(2,401),(11,73),(2,402),(5,161),(2,403),(3,269),(2,404)] (by decide +kernel)) (by decide +kernel)
  · exact witness 16141 16183 16187 16189 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [
        (2,8071), (3,5381), (2,8072), (5,3229), (2,8073), (67,241), (2,8074), (3,5383),
        (2,8075), (31,521), (2,8076), (29,557), (2,8077), (3,5385), (2,8078), (107,151),
        (2,8079), (11,1469), (2,8080), (3,5387), (2,8081), (7,2309), (2,8082), (5,3233),
        (2,8083), (3,5389), (2,8084), (19,851), (2,8085), (103,157), (2,8086), (3,5391),
        (2,8087), (5,3235), (2,8088), (7,2311), (2,8089), (3,5393), (2,8090), (11,1471),
        (2,8091)] (by decide +kernel))
      (gap_factors [(2,8092),(3,5395),(2,8093)] (by decide +kernel))
      (gap_factors [(2,8094)] (by decide +kernel)) (by decide +kernel)
  · exact witness 5741 5743 5749 5779 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,2871)] (by decide +kernel))
      (gap_factors [(2,2872),(3,1915),(2,2873),(7,821),(2,2874)] (by decide +kernel))
      (gap_factors [
        (2,2875), (3,1917), (2,2876), (11,523), (2,2877), (5,1151), (2,2878), (3,1919),
        (2,2879), (13,443), (2,2880), (7,823), (2,2881), (3,1921), (2,2882), (5,1153),
        (2,2883), (73,79), (2,2884), (3,1923), (2,2885), (29,199), (2,2886), (23,251),
        (2,2887), (3,1925), (2,2888), (53,109), (2,2889)] (by decide +kernel)) (by decide +kernel)
  · exact witness 73 79 83 89 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,37),(3,25),(2,38),(7,11),(2,39)] (by decide +kernel))
      (gap_factors [(2,40),(3,27),(2,41)] (by decide +kernel))
      (gap_factors [(2,42),(5,17),(2,43),(3,29),(2,44)] (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem window26 (m : ℤ) (hlo : 26 ≤ m) (hhi : m ≤ 33) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  interval_cases m
  · exact witness 2621 2633 2647 2657 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,1311),(43,61),(2,1312),(3,875),(2,1313),(37,71),(2,1314),(11,239),(2,1315),(3,877),(2,1316)] (by decide +kernel))
      (gap_factors [
        (2,1317), (5,527), (2,1318), (3,879), (2,1319), (7,377), (2,1320), (19,139),
        (2,1321), (3,881), (2,1322), (5,529), (2,1323)] (by decide +kernel))
      (gap_factors [(2,1324),(3,883),(2,1325),(11,241),(2,1326),(7,379),(2,1327),(3,885),(2,1328)] (by decide +kernel)) (by decide +kernel)
  · exact witness 107 109 113 127 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,54)] (by decide +kernel))
      (gap_factors [(2,55),(3,37),(2,56)] (by decide +kernel))
      (gap_factors [(2,57),(5,23),(2,58),(3,39),(2,59),(7,17),(2,60),(11,11),(2,61),(3,41),(2,62),(5,25),(2,63)] (by decide +kernel)) (by decide +kernel)
  · exact witness 659 661 673 677 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,330)] (by decide +kernel))
      (gap_factors [(2,331),(3,221),(2,332),(5,133),(2,333),(23,29),(2,334),(3,223),(2,335),(11,61),(2,336)] (by decide +kernel))
      (gap_factors [(2,337),(3,225),(2,338)] (by decide +kernel)) (by decide +kernel)
  · exact witness 19597 19603 19609 19661 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,9799),(3,6533),(2,9800),(17,1153),(2,9801)] (by decide +kernel))
      (gap_factors [(2,9802),(3,6535),(2,9803),(7,2801),(2,9804)] (by decide +kernel))
      (gap_factors [
        (2,9805), (3,6537), (2,9806), (11,1783), (2,9807), (5,3923), (2,9808), (3,6539),
        (2,9809), (23,853), (2,9810), (7,2803), (2,9811), (3,6541), (2,9812), (5,3925),
        (2,9813), (19,1033), (2,9814), (3,6543), (2,9815), (67,293), (2,9816), (29,677),
        (2,9817), (3,6545), (2,9818), (73,269), (2,9819), (41,479), (2,9820), (3,6547),
        (2,9821), (13,1511), (2,9822), (5,3929), (2,9823), (3,6549), (2,9824), (7,2807),
        (2,9825), (43,457), (2,9826), (3,6551), (2,9827), (5,3931), (2,9828), (11,1787),
        (2,9829), (3,6553), (2,9830)] (by decide +kernel)) (by decide +kernel)
  · exact witness 22189 22193 22229 22247 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,11095),(3,7397),(2,11096)] (by decide +kernel))
      (gap_factors [
        (2,11097), (5,4439), (2,11098), (3,7399), (2,11099), (79,281), (2,11100), (149,149),
        (2,11101), (3,7401), (2,11102), (5,4441), (2,11103), (53,419), (2,11104), (3,7403),
        (2,11105), (7,3173), (2,11106), (97,229), (2,11107), (3,7405), (2,11108), (13,1709),
        (2,11109), (17,1307), (2,11110), (3,7407), (2,11111), (71,313), (2,11112), (5,4445),
        (2,11113), (3,7409), (2,11114)] (by decide +kernel))
      (gap_factors [
        (2,11115), (11,2021), (2,11116), (3,7411), (2,11117), (5,4447), (2,11118), (37,601),
        (2,11119), (3,7413), (2,11120), (23,967), (2,11121), (13,1711), (2,11122), (3,7415),
        (2,11123)] (by decide +kernel)) (by decide +kernel)
  · exact witness 86857 86861 86869 86923 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,43429),(3,28953),(2,43430)] (by decide +kernel))
      (gap_factors [(2,43431),(7,12409),(2,43432),(3,28955),(2,43433),(11,7897),(2,43434)] (by decide +kernel))
      (gap_factors [
        (2,43435), (3,28957), (2,43436), (109,797), (2,43437), (5,17375), (2,43438), (3,28959),
        (2,43439), (13,6683), (2,43440), (283,307), (2,43441), (3,28961), (2,43442), (5,17377),
        (2,43443), (17,5111), (2,43444), (3,28963), (2,43445), (7,12413), (2,43446), (31,2803),
        (2,43447), (3,28965), (2,43448), (113,769), (2,43449), (67,1297), (2,43450), (3,28967),
        (2,43451), (43,2021), (2,43452), (5,17381), (2,43453), (3,28969), (2,43454), (233,373),
        (2,43455), (11,7901), (2,43456), (3,28971), (2,43457), (5,17383), (2,43458), (23,3779),
        (2,43459), (3,28973), (2,43460), (17,5113), (2,43461)] (by decide +kernel)) (by decide +kernel)
  · exact witness 523 541 547 557 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [
        (2,262), (3,175), (2,263), (17,31), (2,264), (23,23), (2,265), (3,177),
        (2,266), (13,41), (2,267), (5,107), (2,268), (3,179), (2,269), (7,77),
        (2,270)] (by decide +kernel))
      (gap_factors [(2,271),(3,181),(2,272),(5,109),(2,273)] (by decide +kernel))
      (gap_factors [(2,274),(3,183),(2,275),(19,29),(2,276),(7,79),(2,277),(3,185),(2,278)] (by decide +kernel)) (by decide +kernel)
  · exact witness 1231 1237 1249 1259 33 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,616),(3,411),(2,617),(5,247),(2,618)] (by decide +kernel))
      (gap_factors [(2,619),(3,413),(2,620),(17,73),(2,621),(11,113),(2,622),(3,415),(2,623),(29,43),(2,624)] (by decide +kernel))
      (gap_factors [(2,625),(3,417),(2,626),(7,179),(2,627),(5,251),(2,628),(3,419),(2,629)] (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem window34 (m : ℤ) (hlo : 34 ≤ m) (hhi : m ≤ 41) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  interval_cases m
  · exact witness 4177 4201 4211 4217 34 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [
        (2,2089), (3,1393), (2,2090), (37,113), (2,2091), (47,89), (2,2092), (3,1395),
        (2,2093), (53,79), (2,2094), (59,71), (2,2095), (3,1397), (2,2096), (7,599),
        (2,2097), (5,839), (2,2098), (3,1399), (2,2099), (13,323), (2,2100)] (by decide +kernel))
      (gap_factors [(2,2101),(3,1401),(2,2102),(5,841),(2,2103),(7,601),(2,2104),(3,1403),(2,2105)] (by decide +kernel))
      (gap_factors [(2,2106),(11,383),(2,2107),(3,1405),(2,2108)] (by decide +kernel)) (by decide +kernel)
  · exact witness 79 83 89 97 35 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,40),(3,27),(2,41)] (by decide +kernel))
      (gap_factors [(2,42),(5,17),(2,43),(3,29),(2,44)] (by decide +kernel))
      (gap_factors [(2,45),(7,13),(2,46),(3,31),(2,47),(5,19),(2,48)] (by decide +kernel)) (by decide +kernel)
  · exact witness 137 139 149 151 36 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,69)] (by decide +kernel))
      (gap_factors [(2,70),(3,47),(2,71),(11,13),(2,72),(5,29),(2,73),(3,49),(2,74)] (by decide +kernel))
      (gap_factors [(2,75)] (by decide +kernel)) (by decide +kernel)
  · exact witness 387977 388009 388051 388057 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [
        (2,193989), (383,1013), (2,193990), (3,129327), (2,193991), (41,9463), (2,193992), (5,77597),
        (2,193993), (3,129329), (2,193994), (7,55427), (2,193995), (17,22823), (2,193996), (3,129331),
        (2,193997), (5,77599), (2,193998), (67,5791), (2,193999), (3,129333), (2,194000), (103,3767),
        (2,194001), (7,55429), (2,194002), (3,129335), (2,194003), (587,661), (2,194004)] (by decide +kernel))
      (gap_factors [
        (2,194005), (3,129337), (2,194006), (53,7321), (2,194007), (5,77603), (2,194008), (3,129339),
        (2,194009), (37,10487), (2,194010), (61,6361), (2,194011), (3,129341), (2,194012), (5,77605),
        (2,194013), (31,12517), (2,194014), (3,129343), (2,194015), (7,55433), (2,194016), (23,16871),
        (2,194017), (3,129345), (2,194018), (13,29849), (2,194019), (173,2243), (2,194020), (3,129347),
        (2,194021), (59,6577), (2,194022), (5,77609), (2,194023), (3,129349), (2,194024), (29,13381),
        (2,194025)] (by decide +kernel))
      (gap_factors [(2,194026),(3,129351),(2,194027),(5,77611),(2,194028)] (by decide +kernel)) (by decide +kernel)
  · exact witness 28961 28979 29009 29017 38 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [
        (2,14481), (11,2633), (2,14482), (3,9655), (2,14483), (83,349), (2,14484), (59,491),
        (2,14485), (3,9657), (2,14486), (7,4139), (2,14487), (5,5795), (2,14488), (3,9659),
        (2,14489)] (by decide +kernel))
      (gap_factors [
        (2,14490), (73,397), (2,14491), (3,9661), (2,14492), (5,5797), (2,14493), (7,4141),
        (2,14494), (3,9663), (2,14495), (53,547), (2,14496), (79,367), (2,14497), (3,9665),
        (2,14498), (107,271), (2,14499), (47,617), (2,14500), (3,9667), (2,14501), (13,2231),
        (2,14502), (5,5801), (2,14503), (3,9669), (2,14504)] (by decide +kernel))
      (gap_factors [(2,14505),(67,433),(2,14506),(3,9671),(2,14507),(5,5803),(2,14508)] (by decide +kernel)) (by decide +kernel)
  · exact witness 2927 2939 2953 2957 39 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,1464),(29,101),(2,1465),(3,977),(2,1466),(7,419),(2,1467),(5,587),(2,1468),(3,979),(2,1469)] (by decide +kernel))
      (gap_factors [
        (2,1470), (17,173), (2,1471), (3,981), (2,1472), (5,589), (2,1473), (7,421),
        (2,1474), (3,983), (2,1475), (13,227), (2,1476)] (by decide +kernel))
      (gap_factors [(2,1477),(3,985),(2,1478)] (by decide +kernel)) (by decide +kernel)
  · exact witness 521 523 541 547 40 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,261)] (by decide +kernel))
      (gap_factors [
        (2,262), (3,175), (2,263), (17,31), (2,264), (23,23), (2,265), (3,177),
        (2,266), (13,41), (2,267), (5,107), (2,268), (3,179), (2,269), (7,77),
        (2,270)] (by decide +kernel))
      (gap_factors [(2,271),(3,181),(2,272),(5,109),(2,273)] (by decide +kernel)) (by decide +kernel)
  · exact witness 38459 38461 38501 38543 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,19230)] (by decide +kernel))
      (gap_factors [
        (2,19231), (3,12821), (2,19232), (5,7693), (2,19233), (11,3497), (2,19234), (3,12823),
        (2,19235), (17,2263), (2,19236), (79,487), (2,19237), (3,12825), (2,19238), (109,353),
        (2,19239), (7,5497), (2,19240), (3,12827), (2,19241), (29,1327), (2,19242), (5,7697),
        (2,19243), (3,12829), (2,19244), (11,3499), (2,19245), (61,631), (2,19246), (3,12831),
        (2,19247), (5,7699), (2,19248), (137,281), (2,19249), (3,12833), (2,19250)] (by decide +kernel))
      (gap_factors [
        (2,19251), (139,277), (2,19252), (3,12835), (2,19253), (7,5501), (2,19254), (97,397),
        (2,19255), (3,12837), (2,19256), (19,2027), (2,19257), (5,7703), (2,19258), (3,12839),
        (2,19259), (13,2963), (2,19260), (7,5503), (2,19261), (3,12841), (2,19262), (5,7705),
        (2,19263), (59,653), (2,19264), (3,12843), (2,19265), (53,727), (2,19266), (11,3503),
        (2,19267), (3,12845), (2,19268), (89,433), (2,19269), (17,2267), (2,19270), (3,12847),
        (2,19271)] (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem window42 (m : ℤ) (hlo : 42 ≤ m) (hhi : m ≤ 49) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  interval_cases m
  · exact witness 142979 142981 142993 143053 42 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,71490)] (by decide +kernel))
      (gap_factors [
        (2,71491), (3,47661), (2,71492), (5,28597), (2,71493), (13,10999), (2,71494), (3,47663),
        (2,71495), (23,6217), (2,71496)] (by decide +kernel))
      (gap_factors [
        (2,71497), (3,47665), (2,71498), (151,947), (2,71499), (29,4931), (2,71500), (3,47667),
        (2,71501), (7,20429), (2,71502), (5,28601), (2,71503), (3,47669), (2,71504), (83,1723),
        (2,71505), (11,13001), (2,71506), (3,47671), (2,71507), (5,28603), (2,71508), (7,20431),
        (2,71509), (3,47673), (2,71510), (17,8413), (2,71511), (89,1607), (2,71512), (3,47675),
        (2,71513), (157,911), (2,71514), (281,509), (2,71515), (3,47677), (2,71516), (11,13003),
        (2,71517), (5,28607), (2,71518), (3,47679), (2,71519), (13,11003), (2,71520), (313,457),
        (2,71521), (3,47681), (2,71522), (5,28609), (2,71523), (53,2699), (2,71524), (3,47683),
        (2,71525), (19,7529), (2,71526)] (by decide +kernel)) (by decide +kernel)
  · exact witness 188017 188021 188029 188107 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,94009),(3,62673),(2,94010)] (by decide +kernel))
      (gap_factors [(2,94011),(11,17093),(2,94012),(3,62675),(2,94013),(7,26861),(2,94014)] (by decide +kernel))
      (gap_factors [
        (2,94015), (3,62677), (2,94016), (59,3187), (2,94017), (5,37607), (2,94018), (3,62679),
        (2,94019), (43,4373), (2,94020), (7,26863), (2,94021), (3,62681), (2,94022), (5,37609),
        (2,94023), (47,4001), (2,94024), (3,62683), (2,94025), (173,1087), (2,94026), (383,491),
        (2,94027), (3,62685), (2,94028), (89,2113), (2,94029), (181,1039), (2,94030), (3,62687),
        (2,94031), (61,3083), (2,94032), (5,37613), (2,94033), (3,62689), (2,94034), (7,26867),
        (2,94035), (13,14467), (2,94036), (3,62691), (2,94037), (5,37615), (2,94038), (31,6067),
        (2,94039), (3,62693), (2,94040), (19,9899), (2,94041), (7,26869), (2,94042), (3,62695),
        (2,94043), (127,1481), (2,94044), (11,17099), (2,94045), (3,62697), (2,94046), (239,787),
        (2,94047), (5,37619), (2,94048), (3,62699), (2,94049), (79,2381), (2,94050), (137,1373),
        (2,94051), (3,62701), (2,94052), (5,37621), (2,94053)] (by decide +kernel)) (by decide +kernel)
  · exact witness 4903 4909 4919 4931 44 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,2452),(3,1635),(2,2453),(7,701),(2,2454)] (by decide +kernel))
      (gap_factors [(2,2455),(3,1637),(2,2456),(17,289),(2,2457),(5,983),(2,2458),(3,1639),(2,2459)] (by decide +kernel))
      (gap_factors [
        (2,2460), (7,703), (2,2461), (3,1641), (2,2462), (5,985), (2,2463), (13,379),
        (2,2464), (3,1643), (2,2465)] (by decide +kernel)) (by decide +kernel)
  · exact witness 1823 1831 1847 1861 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,912),(5,365),(2,913),(3,609),(2,914),(31,59),(2,915)] (by decide +kernel))
      (gap_factors [
        (2,916), (3,611), (2,917), (5,367), (2,918), (11,167), (2,919), (3,613),
        (2,920), (7,263), (2,921), (19,97), (2,922), (3,615), (2,923)] (by decide +kernel))
      (gap_factors [
        (2,924), (43,43), (2,925), (3,617), (2,926), (17,109), (2,927), (5,371),
        (2,928), (3,619), (2,929), (11,169), (2,930)] (by decide +kernel)) (by decide +kernel)
  · exact witness 11719 11731 11743 11777 46 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [
        (2,5860), (3,3907), (2,5861), (19,617), (2,5862), (5,2345), (2,5863), (3,3909),
        (2,5864), (37,317), (2,5865)] (by decide +kernel))
      (gap_factors [
        (2,5866), (3,3911), (2,5867), (5,2347), (2,5868), (11,1067), (2,5869), (3,3913),
        (2,5870), (59,199), (2,5871)] (by decide +kernel))
      (gap_factors [
        (2,5872), (3,3915), (2,5873), (17,691), (2,5874), (31,379), (2,5875), (3,3917),
        (2,5876), (7,1679), (2,5877), (5,2351), (2,5878), (3,3919), (2,5879), (11,1069),
        (2,5880), (19,619), (2,5881), (3,3921), (2,5882), (5,2353), (2,5883), (7,1681),
        (2,5884), (3,3923), (2,5885), (79,149), (2,5886), (61,193), (2,5887), (3,3925),
        (2,5888)] (by decide +kernel)) (by decide +kernel)
  · exact witness 390539 390553 390581 390647 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [
        (2,195270), (17,22973), (2,195271), (3,130181), (2,195272), (5,78109), (2,195273), (109,3583),
        (2,195274), (3,130183), (2,195275), (7,55793), (2,195276)] (by decide +kernel))
      (gap_factors [
        (2,195277), (3,130185), (2,195278), (53,7369), (2,195279), (13,30043), (2,195280), (3,130187),
        (2,195281), (23,16981), (2,195282), (5,78113), (2,195283), (3,130189), (2,195284), (31,12599),
        (2,195285), (71,5501), (2,195286), (3,130191), (2,195287), (5,78115), (2,195288), (11,35507),
        (2,195289), (3,130193), (2,195290)] (by decide +kernel))
      (gap_factors [
        (2,195291), (19,20557), (2,195292), (3,130195), (2,195293), (137,2851), (2,195294), (619,631),
        (2,195295), (3,130197), (2,195296), (7,55799), (2,195297), (5,78119), (2,195298), (3,130199),
        (2,195299), (11,35509), (2,195300), (29,13469), (2,195301), (3,130201), (2,195302), (5,78121),
        (2,195303), (7,55801), (2,195304), (3,130203), (2,195305), (13,30047), (2,195306), (167,2339),
        (2,195307), (3,130205), (2,195308), (47,8311), (2,195309), (97,4027), (2,195310), (3,130207),
        (2,195311), (73,5351), (2,195312), (5,78125), (2,195313), (3,130209), (2,195314), (577,677),
        (2,195315), (31,12601), (2,195316), (3,130211), (2,195317), (5,78127), (2,195318), (13,30049),
        (2,195319), (3,130213), (2,195320), (113,3457), (2,195321), (11,35513), (2,195322), (3,130215),
        (2,195323)] (by decide +kernel)) (by decide +kernel)
  · exact witness 30727 30757 30763 30773 48 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [
        (2,15364), (3,10243), (2,15365), (79,389), (2,15366), (73,421), (2,15367), (3,10245),
        (2,15368), (7,4391), (2,15369), (59,521), (2,15370), (3,10247), (2,15371), (71,433),
        (2,15372), (5,6149), (2,15373), (3,10249), (2,15374), (97,317), (2,15375), (7,4393),
        (2,15376), (3,10251), (2,15377), (5,6151), (2,15378)] (by decide +kernel))
      (gap_factors [(2,15379),(3,10253),(2,15380),(19,1619),(2,15381)] (by decide +kernel))
      (gap_factors [(2,15382),(3,10255),(2,15383),(11,2797),(2,15384),(29,1061),(2,15385),(3,10257),(2,15386)] (by decide +kernel)) (by decide +kernel)
  · exact witness 353 359 367 373 49 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,177),(5,71),(2,178),(3,119),(2,179)] (by decide +kernel))
      (gap_factors [(2,180),(19,19),(2,181),(3,121),(2,182),(5,73),(2,183)] (by decide +kernel))
      (gap_factors [(2,184),(3,123),(2,185),(7,53),(2,186)] (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem window50 (m : ℤ) (hlo : 50 ≤ m) (hhi : m ≤ 57) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  interval_cases m
  · exact witness 3259 3271 3299 3301 50 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [
        (2,1630), (3,1087), (2,1631), (13,251), (2,1632), (5,653), (2,1633), (3,1089),
        (2,1634), (7,467), (2,1635)] (by decide +kernel))
      (gap_factors [
        (2,1636), (3,1091), (2,1637), (5,655), (2,1638), (29,113), (2,1639), (3,1093),
        (2,1640), (17,193), (2,1641), (7,469), (2,1642), (3,1095), (2,1643), (19,173),
        (2,1644), (11,299), (2,1645), (3,1097), (2,1646), (37,89), (2,1647), (5,659),
        (2,1648), (3,1099), (2,1649)] (by decide +kernel))
      (gap_factors [(2,1650)] (by decide +kernel)) (by decide +kernel)
  · exact witness 5333 5347 5351 5381 51 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [
        (2,2667), (5,1067), (2,2668), (3,1779), (2,2669), (19,281), (2,2670), (7,763),
        (2,2671), (3,1781), (2,2672), (5,1069), (2,2673)] (by decide +kernel))
      (gap_factors [(2,2674),(3,1783),(2,2675)] (by decide +kernel))
      (gap_factors [
        (2,2676), (53,101), (2,2677), (3,1785), (2,2678), (11,487), (2,2679), (23,233),
        (2,2680), (3,1787), (2,2681), (31,173), (2,2682), (5,1073), (2,2683), (3,1789),
        (2,2684), (7,767), (2,2685), (41,131), (2,2686), (3,1791), (2,2687), (5,1075),
        (2,2688), (19,283), (2,2689), (3,1793), (2,2690)] (by decide +kernel)) (by decide +kernel)
  · exact witness 2617 2621 2633 2647 52 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,1309),(3,873),(2,1310)] (by decide +kernel))
      (gap_factors [(2,1311),(43,61),(2,1312),(3,875),(2,1313),(37,71),(2,1314),(11,239),(2,1315),(3,877),(2,1316)] (by decide +kernel))
      (gap_factors [
        (2,1317), (5,527), (2,1318), (3,879), (2,1319), (7,377), (2,1320), (19,139),
        (2,1321), (3,881), (2,1322), (5,529), (2,1323)] (by decide +kernel)) (by decide +kernel)
  · exact witness 1004797 1004873 1004903 1004911 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [
        (2,502399), (3,334933), (2,502400), (7,143543), (2,502401), (31,32413), (2,502402), (3,334935),
        (2,502403), (397,2531), (2,502404), (13,77293), (2,502405), (3,334937), (2,502406), (47,21379),
        (2,502407), (5,200963), (2,502408), (3,334939), (2,502409), (17,59107), (2,502410), (29,34649),
        (2,502411), (3,334941), (2,502412), (5,200965), (2,502413), (53,18959), (2,502414), (3,334943),
        (2,502415), (139,7229), (2,502416), (911,1103), (2,502417), (3,334945), (2,502418), (107,9391),
        (2,502419), (11,91349), (2,502420), (3,334947), (2,502421), (7,143549), (2,502422), (5,200969),
        (2,502423), (3,334949), (2,502424), (101,9949), (2,502425), (191,5261), (2,502426), (3,334951),
        (2,502427), (5,200971), (2,502428), (7,143551), (2,502429), (3,334953), (2,502430), (11,91351),
        (2,502431), (71,14153), (2,502432), (3,334955), (2,502433), (43,23369), (2,502434), (41,24509),
        (2,502435), (3,334957), (2,502436)] (by decide +kernel))
      (gap_factors [
        (2,502437), (5,200975), (2,502438), (3,334959), (2,502439), (29,34651), (2,502440), (83,12107),
        (2,502441), (3,334961), (2,502442), (5,200977), (2,502443), (13,77299), (2,502444), (3,334963),
        (2,502445), (19,52889), (2,502446), (23,43691), (2,502447), (3,334965), (2,502448), (197,5101),
        (2,502449), (7,143557), (2,502450), (3,334967), (2,502451)] (by decide +kernel))
      (gap_factors [(2,502452),(5,200981),(2,502453),(3,334969),(2,502454),(113,8893),(2,502455)] (by decide +kernel)) (by decide +kernel)
  · exact witness 283 293 307 311 54 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,142),(3,95),(2,143),(7,41),(2,144),(17,17),(2,145),(3,97),(2,146)] (by decide +kernel))
      (gap_factors [
        (2,147), (5,59), (2,148), (3,99), (2,149), (13,23), (2,150), (7,43),
        (2,151), (3,101), (2,152), (5,61), (2,153)] (by decide +kernel))
      (gap_factors [(2,154),(3,103),(2,155)] (by decide +kernel)) (by decide +kernel)
  · exact witness 2473 2477 2503 2521 55 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,1237),(3,825),(2,1238)] (by decide +kernel))
      (gap_factors [
        (2,1239), (37,67), (2,1240), (3,827), (2,1241), (13,191), (2,1242), (5,497),
        (2,1243), (3,829), (2,1244), (19,131), (2,1245), (47,53), (2,1246), (3,831),
        (2,1247), (5,499), (2,1248), (11,227), (2,1249), (3,833), (2,1250), (41,61),
        (2,1251)] (by decide +kernel))
      (gap_factors [
        (2,1252), (3,835), (2,1253), (23,109), (2,1254), (13,193), (2,1255), (3,837),
        (2,1256), (7,359), (2,1257), (5,503), (2,1258), (3,839), (2,1259), (11,229),
        (2,1260)] (by decide +kernel)) (by decide +kernel)
  · exact witness 1123 1129 1151 1153 56 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,562),(3,375),(2,563),(7,161),(2,564)] (by decide +kernel))
      (gap_factors [
        (2,565), (3,377), (2,566), (11,103), (2,567), (5,227), (2,568), (3,379),
        (2,569), (17,67), (2,570), (7,163), (2,571), (3,381), (2,572), (5,229),
        (2,573), (31,37), (2,574), (3,383), (2,575)] (by decide +kernel))
      (gap_factors [(2,576)] (by decide +kernel)) (by decide +kernel)
  · exact witness 16703 16729 16741 16747 57 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [
        (2,8352), (5,3341), (2,8353), (3,5569), (2,8354), (7,2387), (2,8355), (17,983),
        (2,8356), (3,5571), (2,8357), (5,3343), (2,8358), (73,229), (2,8359), (3,5573),
        (2,8360), (23,727), (2,8361), (7,2389), (2,8362), (3,5575), (2,8363), (43,389),
        (2,8364)] (by decide +kernel))
      (gap_factors [
        (2,8365), (3,5577), (2,8366), (29,577), (2,8367), (5,3347), (2,8368), (3,5579),
        (2,8369), (19,881), (2,8370)] (by decide +kernel))
      (gap_factors [(2,8371),(3,5581),(2,8372),(5,3349),(2,8373)] (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem window58 (m : ℤ) (hlo : 58 ≤ m) (hhi : m ≤ 64) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  interval_cases m
  · exact witness 99277 99289 99317 99347 58 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [
        (2,49639), (3,33093), (2,49640), (7,14183), (2,49641), (101,983), (2,49642), (3,33095),
        (2,49643), (43,2309), (2,49644)] (by decide +kernel))
      (gap_factors [
        (2,49645), (3,33097), (2,49646), (31,3203), (2,49647), (5,19859), (2,49648), (3,33099),
        (2,49649), (109,911), (2,49650), (199,499), (2,49651), (3,33101), (2,49652), (5,19861),
        (2,49653), (13,7639), (2,49654), (3,33103), (2,49655), (47,2113), (2,49656), (19,5227),
        (2,49657), (3,33105), (2,49658)] (by decide +kernel))
      (gap_factors [
        (2,49659), (11,9029), (2,49660), (3,33107), (2,49661), (7,14189), (2,49662), (5,19865),
        (2,49663), (3,33109), (2,49664), (71,1399), (2,49665), (17,5843), (2,49666), (3,33111),
        (2,49667), (5,19867), (2,49668), (7,14191), (2,49669), (3,33113), (2,49670), (11,9031),
        (2,49671), (41,2423), (2,49672), (3,33115), (2,49673)] (by decide +kernel)) (by decide +kernel)
  · exact witness 2345969 2345971 2345989 2346089 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,1172985)] (by decide +kernel))
      (gap_factors [
        (2,1172986), (3,781991), (2,1172987), (5,469195), (2,1172988), (23,101999), (2,1172989), (3,781993),
        (2,1172990), (11,213271), (2,1172991), (17,137999), (2,1172992), (3,781995), (2,1172993), (7,335141),
        (2,1172994)] (by decide +kernel))
      (gap_factors [
        (2,1172995), (3,781997), (2,1172996), (13,180461), (2,1172997), (5,469199), (2,1172998), (3,781999),
        (2,1172999), (61,38459), (2,1173000), (7,335143), (2,1173001), (3,782001), (2,1173002), (5,469201),
        (2,1173003), (109,21523), (2,1173004), (3,782003), (2,1173005), (199,11789), (2,1173006), (29,80897),
        (2,1173007), (3,782005), (2,1173008), (17,138001), (2,1173009), (13,180463), (2,1173010), (3,782007),
        (2,1173011), (23,102001), (2,1173012), (5,469205), (2,1173013), (3,782009), (2,1173014), (7,335147),
        (2,1173015), (103,22777), (2,1173016), (3,782011), (2,1173017), (5,469207), (2,1173018), (43,54559),
        (2,1173019), (3,782013), (2,1173020), (1063,2207), (2,1173021), (7,335149), (2,1173022), (3,782015),
        (2,1173023), (11,213277), (2,1173024), (31,75679), (2,1173025), (3,782017), (2,1173026), (71,33043),
        (2,1173027), (5,469211), (2,1173028), (3,782019), (2,1173029), (37,63407), (2,1173030), (41,57221),
        (2,1173031), (3,782021), (2,1173032), (5,469213), (2,1173033), (347,6761), (2,1173034), (3,782023),
        (2,1173035), (7,335153), (2,1173036), (197,11909), (2,1173037), (3,782025), (2,1173038), (233,10069),
        (2,1173039), (131,17909), (2,1173040), (3,782027), (2,1173041), (547,4289), (2,1173042), (5,469217),
        (2,1173043), (3,782029), (2,1173044)] (by decide +kernel)) (by decide +kernel)
  · exact witness 8017 8039 8053 8059 60 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [
        (2,4009), (3,2673), (2,4010), (13,617), (2,4011), (71,113), (2,4012), (3,2675),
        (2,4013), (23,349), (2,4014), (7,1147), (2,4015), (3,2677), (2,4016), (29,277),
        (2,4017), (5,1607), (2,4018), (3,2679), (2,4019)] (by decide +kernel))
      (gap_factors [
        (2,4020), (11,731), (2,4021), (3,2681), (2,4022), (5,1609), (2,4023), (13,619),
        (2,4024), (3,2683), (2,4025), (83,97), (2,4026)] (by decide +kernel))
      (gap_factors [(2,4027),(3,2685),(2,4028),(7,1151),(2,4029)] (by decide +kernel)) (by decide +kernel)
  · exact witness 1895351 1895357 1895359 1895479 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,947676),(29,65357),(2,947677),(3,631785),(2,947678)] (by decide +kernel))
      (gap_factors [(2,947679)] (by decide +kernel))
      (gap_factors [
        (2,947680), (3,631787), (2,947681), (67,28289), (2,947682), (5,379073), (2,947683), (3,631789),
        (2,947684), (7,270767), (2,947685), (31,61141), (2,947686), (3,631791), (2,947687), (5,379075),
        (2,947688), (11,172307), (2,947689), (3,631793), (2,947690), (17,111493), (2,947691), (7,270769),
        (2,947692), (3,631795), (2,947693), (13,145799), (2,947694), (41,46229), (2,947695), (3,631797),
        (2,947696), (743,2551), (2,947697), (5,379079), (2,947698), (3,631799), (2,947699), (11,172309),
        (2,947700), (109,17389), (2,947701), (3,631801), (2,947702), (5,379081), (2,947703), (23,82409),
        (2,947704), (3,631803), (2,947705), (7,270773), (2,947706), (13,145801), (2,947707), (3,631805),
        (2,947708), (293,6469), (2,947709), (349,5431), (2,947710), (3,631807), (2,947711), (587,3229),
        (2,947712), (5,379085), (2,947713), (3,631809), (2,947714), (149,12721), (2,947715), (179,10589),
        (2,947716), (3,631811), (2,947717), (5,379087), (2,947718), (641,2957), (2,947719), (3,631813),
        (2,947720), (263,7207), (2,947721), (11,172313), (2,947722), (3,631815), (2,947723), (79,23993),
        (2,947724), (17,111497), (2,947725), (3,631817), (2,947726), (7,270779), (2,947727), (5,379091),
        (2,947728), (3,631819), (2,947729), (19,99761), (2,947730), (157,12073), (2,947731), (3,631821),
        (2,947732), (5,379093), (2,947733), (7,270781), (2,947734), (3,631823), (2,947735), (41,46231),
        (2,947736), (37,51229), (2,947737), (3,631825), (2,947738), (97,19541), (2,947739)] (by decide +kernel)) (by decide +kernel)
  · exact witness 36389 36433 36451 36457 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [
        (2,18195), (151,241), (2,18196), (3,12131), (2,18197), (5,7279), (2,18198), (17,2141),
        (2,18199), (3,12133), (2,18200), (89,409), (2,18201), (59,617), (2,18202), (3,12135),
        (2,18203), (7,5201), (2,18204), (23,1583), (2,18205), (3,12137), (2,18206), (13,2801),
        (2,18207), (5,7283), (2,18208), (3,12139), (2,18209), (79,461), (2,18210), (7,5203),
        (2,18211), (3,12141), (2,18212), (5,7285), (2,18213), (73,499), (2,18214), (3,12143),
        (2,18215), (17,2143), (2,18216)] (by decide +kernel))
      (gap_factors [
        (2,18217), (3,12145), (2,18218), (83,439), (2,18219), (13,2803), (2,18220), (3,12147),
        (2,18221), (11,3313), (2,18222), (5,7289), (2,18223), (3,12149), (2,18224), (7,5207),
        (2,18225)] (by decide +kernel))
      (gap_factors [(2,18226),(3,12151),(2,18227),(5,7291),(2,18228)] (by decide +kernel)) (by decide +kernel)
  · exact witness 5581 5591 5623 5639 63 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,2791),(3,1861),(2,2792),(5,1117),(2,2793),(37,151),(2,2794),(3,1863),(2,2795)] (by decide +kernel))
      (gap_factors [
        (2,2796), (7,799), (2,2797), (3,1865), (2,2798), (29,193), (2,2799), (11,509),
        (2,2800), (3,1867), (2,2801), (13,431), (2,2802), (5,1121), (2,2803), (3,1869),
        (2,2804), (71,79), (2,2805), (31,181), (2,2806), (3,1871), (2,2807), (5,1123),
        (2,2808), (41,137), (2,2809), (3,1873), (2,2810), (7,803), (2,2811)] (by decide +kernel))
      (gap_factors [
        (2,2812), (3,1875), (2,2813), (17,331), (2,2814), (13,433), (2,2815), (3,1877),
        (2,2816), (43,131), (2,2817), (5,1127), (2,2818), (3,1879), (2,2819)] (by decide +kernel)) (by decide +kernel)
  · exact witness 541 547 557 563 64 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide)
      (gap_factors [(2,271),(3,181),(2,272),(5,109),(2,273)] (by decide +kernel))
      (gap_factors [(2,274),(3,183),(2,275),(19,29),(2,276),(7,79),(2,277),(3,185),(2,278)] (by decide +kernel))
      (gap_factors [(2,279),(13,43),(2,280),(3,187),(2,281)] (by decide +kernel)) (by decide +kernel)

def H1 : Prop := ∀ m : ℤ, 65 ≤ m → Even m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

def H2 : Prop := ∀ m : ℤ, 65 ≤ m → Odd m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a355971.main := by
  intro hEven hOdd m hm
  by_cases h2 : m ≤ 9
  · exact window2 m (by omega) h2
  by_cases h10 : m ≤ 17
  · exact window10 m (by omega) h10
  by_cases h18 : m ≤ 25
  · exact window18 m (by omega) h18
  by_cases h26 : m ≤ 33
  · exact window26 m (by omega) h26
  by_cases h34 : m ≤ 41
  · exact window34 m (by omega) h34
  by_cases h42 : m ≤ 49
  · exact window42 m (by omega) h42
  by_cases h50 : m ≤ 57
  · exact window50 m (by omega) h50
  by_cases h58 : m ≤ 64
  · exact window58 m (by omega) h58
  rcases Int.even_or_odd m with he | ho
  · exact hEven m (by omega) he
  · exact hOdd m (by omega) ho

end OMA.R_oeis_a355971_R1

