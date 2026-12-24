import OMAReductions.R_OeisA110835_conjecture_R1_H2_R1_H1_R1
import Mathlib

private def isPrimeAux (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else isPrimeAux n (d + 1) fuel

private def isPrimeBool (n : ℕ) : Bool :=
  2 ≤ n && isPrimeAux n 2 (n + 1)

private theorem isPrimeAux_sound (n d fuel : ℕ) (hd : 2 ≤ d) (hfuel : n ≤ d + fuel)
    (h : isPrimeAux n d fuel = true) :
    ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  induction fuel generalizing d with
  | zero => simp [isPrimeAux] at h
  | succ f ih =>
    unfold isPrimeAux at h
    split_ifs at h with hgt hmod
    · intro m hm hsq _; nlinarith
    · intro m hm hsq hdiv
      by_cases heq : m = d
      · subst heq
        have : n % m = 0 := Nat.mod_eq_zero_of_dvd hdiv
        exact hmod (beq_iff_eq.mpr this)
      · exact ih (d + 1) (by omega) (by omega) h m (by omega) hsq hdiv

private theorem isPrimeBool_sound (n : ℕ) (h : isPrimeBool n = true) : n.Prime := by
  unfold isPrimeBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, haux⟩ := h
  have hgo := isPrimeAux_sound n 2 (n + 1) (le_refl 2) (by omega) haux
  rw [Nat.prime_def_lt]
  refine ⟨h2, fun m hmlt hdiv => ?_⟩
  by_contra hne1
  have hm2 : 2 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp at hdiv; omega
    · omega
  by_cases hsq : m * m ≤ n
  · exact hgo m hm2 hsq hdiv
  · obtain ⟨q, hq⟩ := hdiv
    have hq2 : 2 ≤ q := by nlinarith
    have hqsq : q * q ≤ n := by nlinarith
    exact hgo q hq2 hqsq ⟨m, by linarith⟩

private def W : Array (ℕ × ℕ) := #[(43, 53), (59, 67), (73, 83), (97, 101), (113, 127), (137, 149), (157, 173), (191, 197), (211, 227), (241, 257), (277, 293), (307, 331), (347, 367), (383, 401), (421, 443), (463, 487), (509, 541), (557, 577), (601, 631), (653, 677), (709, 733), (757, 787), (821, 853), (877, 907), (937, 967), (997, 1031), (1061, 1091), (1123, 1163), (1193, 1229), (1277, 1297), (1361, 1373), (1409, 1447), (1483, 1523), (1567, 1601), (1657, 1693), (1723, 1777), (1811, 1861), (1901, 1949), (1987, 2027), (2081, 2129), (2179, 2213), (2267, 2309), (2357, 2411), (2459, 2503), (2551, 2609), (2657, 2707), (2767, 2819), (2879, 2917), (2971, 3037), (3083, 3137), (3203, 3251), (3307, 3371), (3433, 3491), (3541, 3607), (3671, 3727), (3793, 3847), (3907, 3989), (4049, 4099), (4177, 4229), (4297, 4357), (4423, 4493), (4561, 4637), (4703, 4783), (4831, 4903), (4973, 5051), (5113, 5189), (5261, 5333), (5407, 5477), (5557, 5639), (5701, 5779), (5857, 5939), (6007, 6089), (6163, 6247), (6323, 6421), (6481, 6563), (6653, 6733), (6823, 6899), (6977, 7057), (7151, 7229), (7321, 7411), (7487, 7573), (7669, 7753), (7841, 7927), (8011, 8101), (8191, 8287), (8377, 8467), (8563, 8663), (8747, 8837), (8933, 9029), (9127, 9221), (9319, 9413), (9511, 9613), (9719, 9803), (9901, 10007), (10103, 10211), (10303, 10427), (10513, 10613), (10723, 10831), (10937, 11027), (11131, 11239), (11351, 11467), (11579, 11677), (11777, 11887), (12007, 12101), (12211, 12323), (12433, 12547), (12659, 12781), (12889, 13001), (13121, 13229), (13367, 13457), (13577, 13691), (13807, 13931), (14051, 14173), (14281, 14401), (14533, 14653), (14767, 14887), (15013, 15131), (15259, 15377), (15511, 15629), (15761, 15877), (16007, 16139), (16267, 16411), (16519, 16649), (16787, 16901), (17033, 17167), (17293, 17431), (17569, 17707), (17827, 17957), (18097, 18229), (18367, 18503), (18637, 18773), (18911, 19051), (19183, 19333), (19463, 19603), (19751, 19889), (20023, 20173), (20323, 20477), (20593, 20743), (20887, 21031), (21179, 21317), (21467, 21611), (21757, 21911), (22063, 22229), (22367, 22501), (22651, 22807), (22961, 23117), (23269, 23417), (23563, 23719), (23873, 24029), (24181, 24337), (24499, 24659), (24809, 24967), (25127, 25301), (25447, 25601), (25763, 25931), (26083, 26249), (26407, 26573), (26737, 26903), (27061, 27239), (27397, 27581), (27733, 27893), (28057, 28229), (28393, 28571), (28751, 28901), (29077, 29243), (29423, 29587), (29759, 29947), (30103, 30293), (30467, 30631), (30803, 30977), (31153, 31333), (31511, 31687), (31873, 32051), (32233, 32401), (32587, 32771), (32957, 33149), (33311, 33493), (33679, 33857), (34057, 34231), (34421, 34603), (34807, 34981), (35159, 35353), (35533, 35729), (35911, 36107), (36293, 36493), (36677, 36871), (37057, 37253), (37447, 37643), (37831, 38039), (38231, 38431), (38629, 38821), (39019, 39209), (39409, 39607), (39821, 40009)]

private def checkEntry (idx : ℕ) : Bool :=
  let k := idx + 7
  let t := W.getD idx (0, 0)
  let p1 := t.1
  let p2 := t.2
  k * (k - 1) < p1 && p1 < k * k && isPrimeBool p1 &&
  k * k < p2 && p2 < k * (k + 1) && isPrimeBool p2

private def checkAll : Bool := (List.range 194).all checkEntry
private theorem checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_OeisA110835_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro k hlo hhi
  let idx := k - 7
  have he := List.all_eq_true.mp checkAll_ok idx (List.mem_range.mpr (by omega))
  unfold checkEntry at he; dsimp only at he
  rw [show idx + 7 = k by omega] at he
  set t := W.getD idx (0, 0)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, hp1⟩, h3⟩, h4⟩, hp2⟩ := he
  exact ⟨⟨t.1, isPrimeBool_sound _ hp1, h1, h2⟩, ⟨t.2, isPrimeBool_sound _ hp2, h3, h4⟩⟩
