import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1

-- Reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1.H1.R1 of step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1.H1
-- Credit: @survexman

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H1_R1

/-- The case `5 ∥ n` (exponent of 5 exactly 1), with 7 free primes ≥ 25. -/
def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,4,true),(5,1,true)] 25 7 (10^21)

/-- Gap box `[3^4, 5^(≥2), 31, 37]` with 5 free primes ≥ 39. -/
def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,4,true),(5,2,false),(31,1,false),(37,1,false)] 39 5 (10^21)

/-- Gap boxes `[3^4, 5^(≥2), 41, 43, X]`, X ∈ {47, 53}, with 4 free primes ≥ X+2. -/
def H3 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,4,true),(5,2,false),(41,1,false),(43,1,false),(47,1,false)] 49 4 (10^21) ∧
    closes [(3,4,true),(5,2,false),(41,1,false),(43,1,false),(53,1,false)] 55 4 (10^21)

theorem main : H1 → H2 → H3 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1.H1 := by
  intro H1 H2 H3 hyp
  obtain ⟨h29, h37, h43, h41, h4143, h31, _⟩ := hyp
  obtain ⟨H3a, H3b⟩ := H3
  intro xs ys h hpw
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain rfl := List.forall₂_nil_left_iff.mp hs2
  obtain ⟨⟨x,c⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨p,a⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨q,b⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨r,g⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨s,k⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain ⟨⟨t,m⟩, _, rfl, hl6⟩ := List.length_eq_succ_iff.mp hl5
  obtain ⟨⟨u,v⟩, _, rfl, hl7⟩ := List.length_eq_succ_iff.mp hl6
  obtain rfl := List.length_eq_zero_iff.mp hl7
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hx,x2,XP,oX,hc,hp,p2,P,oP,ha,hq,q2,Q,oQ,hb,hr,r2,R,oR,hg,hs,s2,S,oS,hk,ht6,t2,T,oT,hm,hu,u2,U,oU,hv,_⟩
  dsimp only at he1 hx hp hq hr hs ht6 hu
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  intro n top hw hdd
  by_cases e11 : e1 = 1
  · subst e11
    refine H1 [(3,4),(5,1)] [(x,c),(p,a),(q,b),(r,g),(s,k),(t,m),(u,v)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ .nil)
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨hx, x2, XP, oX, hc, hp, p2, P, oP, ha, hq, q2, Q, oQ, hb, hr, r2, R, oR, hg, hs, s2, S, oS, hk, ht6, t2, T, oT, hm, hu, u2, U, oU, hv, trivial⟩
  have hge : 2 ≤ e1 := by omega
  by_cases b43 : 43 ≤ x
  · refine h43 [(3,4),(5,e1)] [(x,c),(p,a),(q,b),(r,g),(s,k),(t,m),(u,v)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact (.cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, hge, fun h => absurd h (by decide)⟩ .nil))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨b43, x2, XP, oX, hc, hp, p2, P, oP, ha, hq, q2, Q, oQ, hb, hr, r2, R, oR, hg, hs, s2, S, oS, hk, ht6, t2, T, oT, hm, hu, u2, U, oU, hv, trivial⟩
  by_cases x29 : x = 29
  · subst x29
    refine h29 [(3,4),(5,e1),(29,c)] [(p,a),(q,b),(r,g),(s,k),(t,m),(u,v)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact (.cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, hge, fun h => absurd h (by decide)⟩ (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil)))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨(by omega), p2, P, oP, ha, hq, q2, Q, oQ, hb, hr, r2, R, oR, hg, hs, s2, S, oS, hk, ht6, t2, T, oT, hm, hu, u2, U, oU, hv, trivial⟩
  by_cases x37 : x = 37
  · subst x37
    refine h37 [(3,4),(5,e1),(37,c)] [(p,a),(q,b),(r,g),(s,k),(t,m),(u,v)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact (.cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, hge, fun h => absurd h (by decide)⟩ (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil)))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨(by omega), p2, P, oP, ha, hq, q2, Q, oQ, hb, hr, r2, R, oR, hg, hs, s2, S, oS, hk, ht6, t2, T, oT, hm, hu, u2, U, oU, hv, trivial⟩
  by_cases x31 : x = 31
  · subst x31
    by_cases p37 : p = 37
    · subst p37
      refine H2 [(3,4),(5,e1),(31,c),(37,a)] [(q,b),(r,g),(s,k),(t,m),(u,v)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
      · exact (.cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, hge, fun h => absurd h (by decide)⟩ (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ (.cons ⟨P, rfl, ha, fun h => absurd h (by decide)⟩ .nil))))
      · simp only [List.foldr_cons, List.foldr_nil]
        exact ⟨(show 39 ≤ q by omega), q2, Q, oQ, hb, hr, r2, R, oR, hg, hs, s2, S, oS, hk, ht6, t2, T, oT, hm, hu, u2, U, oU, hv, trivial⟩
    have p39 : 39 ≤ p := by
      obtain ⟨kk, hkk⟩ := id oP
      rcases (show p = 33 ∨ p = 35 ∨ 39 ≤ p by omega) with h | h | h
      · subst h; norm_num at P
      · subst h; norm_num at P
      · exact h
    refine h31 [(3,4),(5,e1),(31,c)] [(p,a),(q,b),(r,g),(s,k),(t,m),(u,v)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact (.cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, hge, fun h => absurd h (by decide)⟩ (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil)))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨p39, p2, P, oP, ha, hq, q2, Q, oQ, hb, hr, r2, R, oR, hg, hs, s2, S, oS, hk, ht6, t2, T, oT, hm, hu, u2, U, oU, hv, trivial⟩
  by_cases x41 : x = 41
  · subst x41
    by_cases p43 : p = 43
    · subst p43
      by_cases q47 : q = 47
      · subst q47
        refine H3a [(3,4),(5,e1),(41,c),(43,a),(47,b)] [(r,g),(s,k),(t,m),(u,v)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
        · exact (.cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, hge, fun h => absurd h (by decide)⟩ (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ (.cons ⟨P, rfl, ha, fun h => absurd h (by decide)⟩ (.cons ⟨Q, rfl, hb, fun h => absurd h (by decide)⟩ .nil)))))
        · simp only [List.foldr_cons, List.foldr_nil]
          exact ⟨(by omega), r2, R, oR, hg, hs, s2, S, oS, hk, ht6, t2, T, oT, hm, hu, u2, U, oU, hv, trivial⟩
      by_cases q53 : q = 53
      · subst q53
        refine H3b [(3,4),(5,e1),(41,c),(43,a),(53,b)] [(r,g),(s,k),(t,m),(u,v)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
        · exact (.cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, hge, fun h => absurd h (by decide)⟩ (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ (.cons ⟨P, rfl, ha, fun h => absurd h (by decide)⟩ (.cons ⟨Q, rfl, hb, fun h => absurd h (by decide)⟩ .nil)))))
        · simp only [List.foldr_cons, List.foldr_nil]
          exact ⟨(by omega), r2, R, oR, hg, hs, s2, S, oS, hk, ht6, t2, T, oT, hm, hu, u2, U, oU, hv, trivial⟩
      have q55 : 55 ≤ q := by
        obtain ⟨kk, hkk⟩ := id oQ
        rcases (show q = 45 ∨ q = 47 ∨ q = 49 ∨ q = 51 ∨ q = 53 ∨ 55 ≤ q by omega) with h | h | h | h | h | h
        · subst h; norm_num at Q
        · exact absurd h q47
        · subst h; norm_num at Q
        · subst h; norm_num at Q
        · exact absurd h q53
        · exact h
      refine h4143 [(3,4),(5,e1),(41,c),(43,a)] [(q,b),(r,g),(s,k),(t,m),(u,v)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
      · exact (.cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, hge, fun h => absurd h (by decide)⟩ (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ (.cons ⟨P, rfl, ha, fun h => absurd h (by decide)⟩ .nil))))
      · simp only [List.foldr_cons, List.foldr_nil]
        exact ⟨q55, q2, Q, oQ, hb, hr, r2, R, oR, hg, hs, s2, S, oS, hk, ht6, t2, T, oT, hm, hu, u2, U, oU, hv, trivial⟩
    have p45 : 45 ≤ p := by
      rcases (show p = 43 ∨ p = 44 ∨ 45 ≤ p by omega) with h | h | h
      · exact absurd h p43
      · subst h; norm_num at P
      · exact h
    refine h41 [(3,4),(5,e1),(41,c)] [(p,a),(q,b),(r,g),(s,k),(t,m),(u,v)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact (.cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, hge, fun h => absurd h (by decide)⟩ (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil)))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨p45, p2, P, oP, ha, hq, q2, Q, oQ, hb, hr, r2, R, oR, hg, hs, s2, S, oS, hk, ht6, t2, T, oT, hm, hu, u2, U, oU, hv, trivial⟩
  exfalso
  have u1 : x < 43 := by omega
  interval_cases x <;> first | omega | (norm_num at XP)


end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H1_R1
