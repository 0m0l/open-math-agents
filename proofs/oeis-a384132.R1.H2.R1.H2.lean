import OMAReductions.R_oeis_a384132_R1_H2_R1

-- Credit: @syominnikita
-- Every required product is divisible by one of the bases in the table.
-- Scaling its four entries by the quotient gives a representation of the product.
namespace FourCubeProducts

open OMA.S_oeis_a384132

private structure Row where
  n : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  w : ℕ

private def rows : List Row := [
  ⟨14,2,3,8,13⟩,
  ⟨18,4,7,8,17⟩,
  ⟨20,11,12,13,14⟩,
  ⟨13,1,5,7,12⟩,
  ⟨23,6,14,15,18⟩,
  ⟨33,3,14,15,31⟩,
  ⟨34,11,13,24,28⟩,
  ⟨38,3,5,28,32⟩,
  ⟨31,9,13,17,28⟩,
  ⟨37,6,16,28,29⟩,
  ⟨32,7,8,17,30⟩,
  ⟨35,8,11,12,34⟩,
  ⟨41,5,6,21,39⟩,
  ⟨43,15,28,29,31⟩,
  ⟨53,3,35,36,39⟩,
  ⟨59,21,23,26,55⟩,
  ⟨87,14,39,54,76⟩,
  ⟨55,17,19,28,51⟩,
  ⟨51,7,16,29,47⟩,
  ⟨44,16,24,29,35⟩,
  ⟨67,7,17,43,60⟩,
  ⟨73,22,28,41,66⟩,
  ⟨79,7,25,47,72⟩,
  ⟨83,5,7,39,80⟩,
  ⟨89,6,15,35,87⟩,
  ⟨97,1,20,42,94⟩,
  ⟨101,12,13,44,98⟩,
  ⟨103,16,20,63,94⟩,
  ⟨107,22,35,36,104⟩,
  ⟨109,14,16,61,102⟩,
  ⟨75,13,23,54,63⟩,
  ⟨94,5,28,43,90⟩,
  ⟨57,13,23,28,53⟩,
  ⟨49,2,13,33,43⟩,
  ⟨81,8,21,51,73⟩,
  ⟨122,21,50,75,108⟩,
  ⟨142,7,16,66,137⟩,
  ⟨226,7,38,46,225⟩,
  ⟨85,7,22,65,69⟩,
  ⟨77,14,21,34,74⟩,
  ⟨95,8,23,45,91⟩,
  ⟨116,21,48,60,107⟩,
  ⟨45,10,13,14,44⟩,
  ⟨63,2,15,27,61⟩,
  ⟨119,5,32,37,117⟩,
  ⟨145,13,56,57,139⟩,
  ⟨141,28,36,69,134⟩,
  ⟨183,9,27,43,182⟩,
  ⟨213,4,59,103,203⟩,
  ⟨319,14,34,127,312⟩,
  ⟨339,59,75,112,333⟩,
  ⟨125,7,26,63,119⟩,
  ⟨242,77,101,109,225⟩,
  ⟨187,41,52,99,175⟩,
  ⟨209,20,84,130,185⟩,
  ⟨235,22,36,91,230⟩,
  ⟨305,65,74,75,301⟩,
  ⟨355,42,69,103,351⟩,
  ⟨517,28,97,131,513⟩,
  ⟨565,14,61,138,562⟩,
  ⟨671,56,90,223,662⟩,
  ⟨781,60,115,177,777⟩,
  ⟨1243,86,91,148,1242⟩,
  ⟨841,44,49,244,834⟩,
  ⟨1331,179,279,406,1313⟩,
  ⟨133,8,40,45,130⟩,
  ⟨203,14,27,70,200⟩,
  ⟨323,39,47,53,322⟩,
  ⟨329,44,73,104,324⟩,
  ⟨427,78,99,150,418⟩,
  ⟨493,19,79,188,483⟩,
  ⟨497,25,26,113,495⟩,
  ⟨551,47,54,162,546⟩,
  ⟨791,23,36,122,790⟩,
  ⟨799,14,130,223,792⟩,
  ⟨893,66,77,274,884⟩,
  ⟨1037,2,105,227,1033⟩,
  ⟨1159,113,118,235,1155⟩,
  ⟨1207,7,237,338,1195⟩,
  ⟨1349,99,255,315,1340⟩,
  ⟨1363,75,342,400,1344⟩,
  ⟨1769,78,185,342,1764⟩,
  ⟨1921,3,55,280,1919⟩,
  ⟨2059,79,315,456,2049⟩,
  ⟨2147,147,290,410,2140⟩,
  ⟨2867,179,283,357,2864⟩,
  ⟨3277,260,313,525,3271⟩,
  ⟨3337,193,297,322,3335⟩,
  ⟨4331,83,234,350,4330⟩,
  ⟨5311,230,280,823,5304⟩,
  ⟨6893,20,518,1000,6885⟩,
  ⟨8023,261,523,1114,8015⟩,
  ⟨289,37,107,136,273⟩,
  ⟨361,44,55,109,357⟩,
  ⟨2209,42,193,332,2206⟩,
  ⟨3721,37,284,609,3715⟩,
  ⟨5041,331,399,655,5036⟩,
  ⟨12769,273,462,718,12768⟩]

private def valid (r : Row) : Prop :=
  0 < r.x ∧ r.x < r.y ∧ r.y < r.z ∧ r.z < r.w ∧
  r.x^3 + r.y^3 + r.z^3 + r.w^3 = r.n^3

private instance (r : Row) : Decidable (valid r) := by
  unfold valid
  infer_instance

private theorem valid_rows : ∀ r ∈ rows, valid r := by
  have h : rows.all (fun r => decide (valid r)) = true := by decide +kernel
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

private def covered (n : ℕ) : Bool := rows.any (fun r => n % r.n == 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem coverage : ∀ a b : Fin 122,
    121 < a.val * b.val → covered (a.val * b.val) = true := by
  decide +kernel

theorem solve : OMA.R_oeis_a384132_R1_H2_R1.H2 := by
  intro a b _ _ ha hb hp _
  obtain ⟨r, hr, hit⟩ := List.any_eq_true.mp
    (coverage ⟨a, by omega⟩ ⟨b, by omega⟩ hp)
  have hd : r.n ∣ a*b := Nat.dvd_of_mod_eq_zero (by simpa using hit)
  obtain ⟨k, hk⟩ := hd
  have hpos : 0 < k := by
    by_contra! h
    have hz : k = 0 := by omega
    simp [hz] at hk
    omega
  obtain ⟨hx, hxy, hyz, hzw, he⟩ := valid_rows r hr
  rw [hk]
  refine ⟨r.x*k, r.y*k, r.z*k, r.w*k, Nat.mul_pos hx hpos,
    Nat.mul_lt_mul_of_pos_right hxy hpos, Nat.mul_lt_mul_of_pos_right hyz hpos,
    Nat.mul_lt_mul_of_pos_right hzw hpos, ?_⟩
  simp only [mul_pow, ← Nat.add_mul, he]

end FourCubeProducts

theorem OMA.solution : OMA.R_oeis_a384132_R1_H2_R1.H2 := FourCubeProducts.solve
