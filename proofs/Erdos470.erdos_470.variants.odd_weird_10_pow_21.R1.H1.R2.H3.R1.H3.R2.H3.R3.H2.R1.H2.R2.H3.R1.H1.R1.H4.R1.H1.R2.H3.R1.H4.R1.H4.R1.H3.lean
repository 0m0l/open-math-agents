import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H1_R2_H3_R1_H4_R1_H4_R1

/-
Credit: @vincentkoc.

Eliminates the 1223, 1327 box in Wenjie Fang’s odd weird number bound
(https://arxiv.org/abs/2207.12906). Forty distinct divisor
additions suffice uniformly over the two free primes, by multi-affine interpolation.
The geometric sigma and product lemmas adapt mnewlin’s OMA PR 239929.
-/

namespace OMA.Weird1223


private abbrev HasSum (l : List ℕ) (t : ℕ) := ∃ z : List ℕ, z.Sublist l ∧ z.sum = t

private def mask : List ℕ → ℕ
  | [] => 1
  | x :: xs => let b := mask xs; b ||| (b <<< x)

private theorem mask_sound (xs : List ℕ) (t : ℕ) (h : (mask xs).testBit t = true) :
    HasSum xs t := by
  induction xs generalizing t with
  | nil =>
    have ht := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    exact ⟨[], .slnil, by simp [ht]⟩
  | cons x xs ih =>
    simp only [mask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hx, h⟩
    · obtain ⟨z, hz, ht⟩ := ih t h
      exact ⟨z, hz.cons x, ht⟩
    · obtain ⟨z, hz, ht⟩ := ih (t-x) h
      exact ⟨x::z, hz.cons_cons x, by simp only [List.sum_cons]; omega⟩

private def seed : List ℕ :=
  [1,3,5,7,11,15,21,33,35,55,77,105,165,231,385,1155,1223,1327,3669,3981]

private theorem covered_bits (start len t : ℕ)
    (cert : (mask seed >>> start) % 2^len = 2^len-1)
    (hl : start ≤ t) (hh : t-start < len) : HasSum seed t := by
  apply mask_sound
  have h := congrArg (fun z : ℕ => z.testBit (t-start)) cert
  simpa [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hh, Nat.add_sub_of_le hl] using h

set_option maxRecDepth 4096 in
private theorem seed_cover (t : ℕ) (hl : 1158 ≤ t) (hh : t ≤ 11346) :
    HasSum seed t := by
  exact covered_bits 1158 10189 t (by decide +kernel) hl (by omega)

set_option maxRecDepth 4096 in
private theorem seed_small (t : ℕ) (ht : t < 1158) (hm : t % 12 = 6) :
    HasSum seed t := by
  exact covered_bits 3 1144 t (by decide +kernel) (by omega) (by omega)

private structure Form where
  con : ℕ
  left : ℕ
  right : ℕ
  both : ℕ
  deriving DecidableEq

private def val (a : Form) (r s : ℕ) : ℕ :=
  a.con + a.left*r + a.right*s + a.both*r*s

private def plus (a b : Form) : Form :=
  ⟨a.con+b.con,a.left+b.left,a.right+b.right,a.both+b.both⟩

private theorem val_plus (a b : Form) (r s : ℕ) :
    val (plus a b) r s = val a r s + val b r s := by simp only [val,plus]; ring

private def corners (a b : Form) : Bool :=
  decide (val a 1361 1361 ≤ val b 1361 1361 ∧ val a 1361 3403 ≤ val b 1361 3403 ∧
    val a 3403 1361 ≤ val b 3403 1361 ∧ val a 3403 3403 ≤ val b 3403 3403)

private theorem line_le {a b c d l h x : ℕ} (hl : l ≤ x) (hh : x ≤ h)
    (u : a+b*l ≤ c+d*l) (v : a+b*h ≤ c+d*h) : a+b*x ≤ c+d*x := by
  by_cases hs : b ≤ d
  · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hl
    nlinarith only [u, Nat.mul_le_mul_right z hs]
  · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hh
    nlinarith only [v, Nat.mul_le_mul_right z (Nat.le_of_lt (Nat.lt_of_not_ge hs))]

private theorem corners_sound {a b : Form} {r s : ℕ} (h : corners a b = true)
    (lr : 1361 ≤ r) (ur : r ≤ 3403) (ls : 1361 ≤ s) (us : s ≤ 3403) :
    val a r s ≤ val b r s := by
  obtain ⟨h00,h01,h10,h11⟩ := of_decide_eq_true h
  have along_r (j : ℕ) (u : val a 1361 j ≤ val b 1361 j)
      (v : val a 3403 j ≤ val b 3403 j) : val a r j ≤ val b r j := by
    have eqv (c : Form) (x : ℕ) : val c x j = (c.con+c.right*j)+(c.left+c.both*j)*x := by
      simp only [val]; ring
    simp only [eqv] at u v ⊢
    exact line_le lr ur u v
  have u := along_r _ h00 h10
  have v := along_r _ h01 h11
  have eqv (c : Form) (y : ℕ) : val c r y = (c.con+c.left*r)+(c.right+c.both*r)*y := by
    simp only [val]; ring
  simp only [eqv] at u v ⊢
  exact line_le ls us u v

private abbrev Tag := ℕ × Bool × Bool

private def num (r s : ℕ) (t : Tag) : ℕ :=
  t.1 * (if t.2.1 then r else 1) * (if t.2.2 then s else 1)

private def form (t : Tag) : Form :=
  match t with
  | (d,false,false) => ⟨d,0,0,0⟩
  | (d,true,false) => ⟨0,d,0,0⟩
  | (d,false,true) => ⟨0,0,d,0⟩
  | (d,true,true) => ⟨0,0,0,d⟩

private theorem val_form (t : Tag) (r s : ℕ) : val (form t) r s = num r s t := by
  rcases t with ⟨d,b,c⟩; cases b <;> cases c <;> simp [val,form,num]

private def checkSteps : List Tag → Form → Bool
  | [], a => corners ⟨0,0,0,2*1223*1327⟩ a
  | t :: ts, a => corners (form t) a && checkSteps ts (plus a (form t))

private theorem extend (x w t : ℕ) (l : List ℕ) (hx : x ≤ w)
    (h : ∀ i, 1158 ≤ i → i < 1158+w → HasSum l i)
    (hl : 1158 ≤ t) (hh : t < 1158+w+x) : HasSum (x::l) t := by
  by_cases ht : t < 1158+w
  · obtain ⟨y,hy,he⟩ := h t hl ht
    exact ⟨y,hy.cons x,he⟩
  · obtain ⟨y,hy,he⟩ := h (t-x) (by omega) (by omega)
    exact ⟨x::y,hy.cons_cons x,by simp only [List.sum_cons]; omega⟩

private theorem steps_sound (r s : ℕ) (lr : 1361 ≤ r) (ur : r ≤ 3403)
    (ls : 1361 ≤ s) (us : s ≤ 3403) (ts : List Tag) (a : Form) (l : List ℕ)
    (cert : checkSteps ts a = true)
    (h : ∀ i, 1158 ≤ i → i < 1158+val a r s → HasSum l i)
    (t : ℕ) (ht : 1158 ≤ t) (hub : t ≤ 2*1223*1327*r*s) :
    HasSum (ts.reverse.map (num r s) ++ l) t := by
  induction ts generalizing a l with
  | nil =>
    have hv := corners_sound cert lr ur ls us
    have hv₂ : 2*1223*1327*r*s ≤ val a r s := by simpa only [val,zero_mul,zero_add] using hv
    simpa using h t ht (by omega)
  | cons d ds ih =>
    obtain ⟨hd,hs⟩ := Bool.and_eq_true_iff.mp cert
    have hx := corners_sound hd lr ur ls us
    rw [val_form] at hx
    have hg := ih (plus a (form d)) (num r s d :: l) hs (by
      intro i hi hj
      rw [val_plus,val_form] at hj
      exact extend _ _ _ _ hx h hi (by omega))
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using hg


-- Each (d,b,c) denotes d times the indicated subset of the two free primes.
-- The order lets the four corner inequalities certify every interval extension.
private def schedule : List Tag :=
  [(9289,false,false),(18345,false,false),(27867,false,false),(46445,false,false),
   (102179,false,false),(201795,false,false),(306537,false,false),(510895,false,false),
   (470855,false,false),(1622921,false,false),(1532685,false,false),(1327,false,true),
   (4868763,false,false),(11360447,false,false),(17852131,false,false),(34081341,false,false),
   (56802235,false,false),(124964917,false,false),(170406705,false,false),(374894751,false,false),
   (624824585,false,false),(306537,false,true),(510895,false,true),(1874473755,false,false),
   (1622921,false,true),(1622921,true,false),(1327,true,true),(4868763,false,true),
   (8114605,false,true),(17852131,false,true),(34081341,false,true),(56802235,false,true),
   (124964917,false,true),(170406705,false,true),(374894751,false,true),(624824585,false,true),
   (306537,true,true),(510895,true,true),(1874473755,false,true),(1622921,true,true)]

private def roster : List Tag := schedule.reverse ++ seed.map fun d => (d,false,false)

set_option maxRecDepth 4096 in
private theorem roster_cover {r s t : ℕ} (lr : 1361 ≤ r) (ur : r ≤ 3403)
    (ls : 1361 ≤ s) (us : s ≤ 3403) (hm : t % 12 = 6) (hub : t ≤ 2*1223*1327*r*s) :
    HasSum (roster.map (num r s)) t := by
  have he : (seed.map fun d => (d,false,false)).map (num r s) = seed := by
    simp [List.map_map, Function.comp_def, num]
  simp only [roster,List.map_append,he]
  by_cases hl : 1158 ≤ t
  · exact steps_sound r s lr ur ls us schedule ⟨10189,0,0,0⟩ seed (by decide +kernel)
      (fun i hi hj => seed_cover i hi (by simp [val] at hj; omega)) t hl hub
  · obtain ⟨z,hz,hh⟩ := seed_small t (by omega) hm
    exact ⟨z,hz.trans (List.sublist_append_right _ _),hh⟩

private abbrev core : ℕ := 1155*1223*1327

set_option maxRecDepth 4096 in
private theorem prime_1223 : Nat.Prime 1223 := by decide

set_option maxRecDepth 4096 in
private theorem prime_1327 : Nat.Prime 1327 := by decide

private theorem core_not_dvd {p : ℕ} (hp : p.Prime) (hl : 1361 ≤ p) : ¬ p ∣ core := by
  have hh : 1155 = 3*5*7*11 := by decide
  simp only [core, hp.dvd_mul, hh]
  have no {q : ℕ} (hq : q.Prime) (hs : q < p) : ¬p ∣ q := by
    rw [Nat.dvd_prime hq]; have := hp.two_le; omega
  exact fun h => by
    rcases h with ((((h|h)|h)|h)|h)|h
    · exact no (by decide : Nat.Prime 3) (by omega) h
    · exact no (by decide : Nat.Prime 5) (by omega) h
    · exact no (by decide : Nat.Prime 7) (by omega) h
    · exact no (by decide : Nat.Prime 11) (by omega) h
    · exact no prime_1223 (by omega) h
    · exact no prime_1327 (by omega) h

private theorem flag {d r s : ℕ} {b c : Bool} (hr : r.Prime) (hd : ¬ r ∣ d)
    (hrs : ¬ r ∣ s) : r ∣ num r s (d,b,c) ↔ b = true := by
  cases b <;> cases c <;> simp [num,hr.dvd_mul,hd,hrs]

private theorem flag' {d r s : ℕ} {b c : Bool} (hs : s.Prime) (hd : ¬ s ∣ d)
    (hrs : ¬ s ∣ r) : s ∣ num r s (d,b,c) ↔ c = true := by
  cases b <;> cases c <;> simp [num,hs.dvd_mul,hd,hrs]

set_option maxRecDepth 4096 in
private theorem cert_tags (t : Tag) (ht : t ∈ roster) : t.1 ∣ core := by
  have h : roster.all (fun t => decide (t.1 ∣ core)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ ht)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem represented {r s t : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r < s)
    (lr : 1361 ≤ r) (us : s ≤ 3403) (hm : t % 12 = 6) (hub : t ≤ 2*1223*1327*r*s) :
    ∃ z : Finset ℕ, (∀ x ∈ z, x ∣ core*r*s) ∧ ∑ x ∈ z, x = t := by
  have d1 : ¬r ∣ s := fun h => ((Nat.dvd_prime hs).mp h).elim (by have := hr.two_le; omega) (by omega)
  have d2 : ¬s ∣ r := fun h => ((Nat.dvd_prime hr).mp h).elim (by have := hs.two_le; omega) (by omega)
  have nd : (roster.map (num r s)).Nodup := by
    apply List.Nodup.map_on _ (by decide +kernel : roster.Nodup)
    rintro ⟨d,b,c⟩ ht ⟨e,f,g⟩ hu he
    have noR {x : Tag} (h : x ∈ roster) : ¬r ∣ x.1 := fun h' =>
      core_not_dvd hr lr (h'.trans (cert_tags _ h))
    have noS {x : Tag} (h : x ∈ roster) : ¬s ∣ x.1 := fun h' =>
      core_not_dvd hs (by omega) (h'.trans (cert_tags _ h))
    have hb : b = f := by
      have hi : (b=true) ↔ (f=true) := by
        rw [← flag (c:=c) hr (noR ht) d1, ← flag (c:=g) hr (noR hu) d1, he]
      cases b <;> cases f <;> simp_all
    have hc : c = g := by
      have hi : (c=true) ↔ (g=true) := by
        rw [← flag' (b:=b) hs (noS ht) d2, ← flag' (b:=f) hs (noS hu) d2, he]
      cases c <;> cases g <;> simp_all
    subst f; subst g
    have hd : d = e := by
      cases b <;> cases c <;> simp [num,hr.ne_zero,hs.ne_zero] at he <;> exact he
    rw [hd]
  obtain ⟨z,hz,he⟩ := roster_cover lr (by omega) (by omega) us hm hub
  refine ⟨z.toFinset,?_,?_⟩
  · intro x hx
    obtain ⟨⟨d,b,c⟩,ht,rfl⟩ := List.mem_map.mp (hz.subset (List.mem_toFinset.mp hx))
    have hd := cert_tags _ ht
    have hbr : (if b then r else 1) ∣ r := by cases b <;> simp
    have hcs : (if c then s else 1) ∣ s := by cases c <;> simp
    exact mul_dvd_mul (mul_dvd_mul hd hbr) hcs
  · have eqsum (v : List ℕ) (hv : v.Nodup) : ∑ x ∈ v.toFinset, x = v.sum := by
      induction v with
      | nil => simp
      | cons x xs ih =>
        obtain ⟨hx,hn⟩ := List.nodup_cons.mp hv
        simp [Finset.sum_insert, hx, ih hn]
    exact (eqsum _ (nd.sublist hz)).trans he

open Finset ArithmeticFunction

-- The geometric sigma bound and pairwise-coprime product calculation are adapted
-- from mnewlin's OMA PR 239929 on the 1447–1459 boxes.
private lemma mul_geom_lt (p e : ℕ) (hp : 2 ≤ p) :
    (p - 1) * ∑ k ∈ range (e + 1), p ^ k < p * p ^ e := by
  have h1 : (p - 1) * ∑ k ∈ range (e + 1), p ^ k = p ^ (e + 1) - 1 := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [sum_range_succ, mul_add, ih]
      have ha : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ (by omega)
      have hc : p ^ (e + 1 + 1) = p * p ^ (e + 1) := pow_succ' p (e + 1)
      have hb : p ^ (e + 1) ≤ p * p ^ (e + 1) := Nat.le_mul_of_pos_left _ (by omega)
      rw [Nat.sub_mul, one_mul, hc]
      omega
  have h2 : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ (by omega)
  rw [h1, ← pow_succ' p e]
  omega

private lemma sigma_step_lt {q p e : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p) (hp : p.Prime) :
    (q - 1) * sigma 1 (p ^ e) < q * p ^ e := by
  rw [sigma_one_apply_prime_pow hp]
  have h1 := mul_geom_lt p e hp.two_le
  have h2 : (q - 1) * p ≤ q * (p - 1) := by
    rcases q with _ | q; · omega
    rcases p with _ | p; · omega
    simp only [Nat.add_sub_cancel]
    nlinarith
  have h3 : 0 < q - 1 := by omega
  have h4 : 0 < p - 1 := by have := hp.two_le; omega
  have hm : (p - 1) * ((q - 1) * ∑ k ∈ range (e + 1), p ^ k) < (p - 1) * (q * p ^ e) := by
    calc (p - 1) * ((q - 1) * ∑ k ∈ range (e + 1), p ^ k)
        = (q - 1) * ((p - 1) * ∑ k ∈ range (e + 1), p ^ k) := by ring
      _ < ((q - 1) * p) * p ^ e := by
          rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left h1 h3
      _ ≤ (q * (p - 1)) * p ^ e := Nat.mul_le_mul_right _ h2
      _ = (p - 1) * (q * p ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left hm

private lemma mul_lt_mul_nat {a b c d : ℕ} (h1 : a < b) (h2 : c < d) :
    a * c < b * d :=
  Nat.mul_lt_mul_of_lt_of_lt h1 h2

private lemma coprime_list_pow {p e : ℕ} (hp : p.Prime) : ∀ {ts : List (ℕ × ℕ)},
    (∀ x ∈ ts, x.1.Prime) → (∀ x ∈ ts, p < x.1) →
    Nat.Coprime (p ^ e) (ts.map fun (q, f) => q ^ f).prod
  | [], _, _ => by simp
  | (q, f) :: ts, hts, hlt => by
    have hq : q.Prime := hts (q, f) (by simp)
    have hne : p ≠ q := (hlt (q, f) (by simp)).ne
    have h1 : Nat.Coprime (p ^ e) (q ^ f) :=
      (hp.coprime_iff_not_dvd.mpr fun hd =>
        hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)).pow e f
    simp only [List.map_cons, List.prod_cons]
    exact h1.mul_right (coprime_list_pow hp
      (fun x hx => hts x (List.mem_cons_of_mem _ hx))
      (fun x hx => hlt x (List.mem_cons_of_mem _ hx)))

private lemma sigma_prod_eq : ∀ {l : List (ℕ × ℕ)},
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    sigma 1 (l.map fun (p, e) => p ^ e).prod =
      (l.map fun (p, e) => sigma 1 (p ^ e)).prod
  | [], _, _ => by simp
  | (p, e) :: ts, hpr, hpw => by
    simp only [List.pairwise_cons] at hpw
    have hp : p.Prime := hpr (p, e) (by simp)
    have hcop := coprime_list_pow (e := e) hp
      (fun x hx => hpr x (List.mem_cons_of_mem _ hx)) hpw.1
    have ih := sigma_prod_eq (fun x hx => hpr x (List.mem_cons_of_mem _ hx)) hpw.2
    simp only [List.map_cons, List.prod_cons]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, ih]

private def big (r s a b c d : ℕ) := 1223^a*(1327^b*(r^c*s^d))
private def sig (r s a b c d : ℕ) :=
  sigma 1 (1223^a)*(sigma 1 (1327^b)*(sigma 1 (r^c)*sigma 1 (s^d)))
private def radical (r s : ℕ) := 1223*1327*r*s
private def squareSigma (r s : ℕ) := 2304*1224*1328*(r+1)*(s+1)

private theorem sig_one {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  simpa [Finset.sum_range_succ, add_comm] using (sigma_one_apply_prime_pow (i:=1) hp)

private theorem sig_two {p : ℕ} (hp : p.Prime) : sigma 1 (p^2) = p^2+p+1 := by
  rw [sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ] <;> ring

set_option maxHeartbeats 2000000 in
private theorem exact_sigma {r s : ℕ} (lr : 1327 < r) (rs : r < s) (hr : r.Prime)
    (hs : s.Prime) (a b c d : ℕ) :
    sigma 1 (1155*big r s a b c d) = 2304*sig r s a b c d := by
  let xs : List (ℕ × ℕ) := [(3,1),(5,1),(7,1),(11,1),(1223,a),(1327,b),(r,c),(s,d)]
  have primes : ∀ x ∈ xs, x.1.Prime := by
    intro x hx
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact hr | exact hs | exact prime_1223 | exact prime_1327 | decide
  have inc : xs.Pairwise (fun x y => x.1 < y.1) := by
    simp [xs,List.pairwise_cons] <;> omega
  have eqn := sigma_prod_eq primes inc
  simp only [xs,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,pow_one,
    sig_one (by decide : Nat.Prime 3),sig_one (by decide : Nat.Prime 5),
    sig_one (by decide : Nat.Prime 7),sig_one (by decide : Nat.Prime 11)] at eqn
  convert eqn using 1
  · congr 1; dsimp [big]; ring
  · dsimp [sig]; ring

private theorem prime_gap {r : ℕ} (hr : r.Prime) (lo : 1329 ≤ r) : 1361 ≤ r := by
  by_contra! h
  interval_cases r <;> norm_num at hr

set_option maxHeartbeats 2000000 in
private theorem last_bound {r s a b c d : ℕ} (lr : 1361 ≤ r) (hr : r.Prime) (hs : s.Prime)
    (ab : 2310*big r s a b c d < 2304*sig r s a b c d) : s ≤ 3403 := by
  by_contra! bad
  have h := mul_lt_mul_nat
    (sigma_step_lt (e:=a) (by decide : 2 ≤ 1223) le_rfl prime_1223)
    (mul_lt_mul_nat (sigma_step_lt (e:=b) (by decide : 2 ≤ 1327) le_rfl prime_1327)
      (mul_lt_mul_nat (sigma_step_lt (e:=c) (by decide : 2 ≤ 1361) lr hr)
        (sigma_step_lt (e:=d) (by decide : 2 ≤ 3404) bad hs)))
  have hb : (1222*1326*1360*3403)*sig r s a b c d < (1223*1327*1361*3404)*big r s a b c d := by
    convert h using 1 <;> dsimp [big,sig] <;> ring
  omega

set_option maxHeartbeats 2000000 in
private theorem exponent_budget {r s a b c d : ℕ} (lr : 1361 ≤ r) (rs : r < s)
    (bound : 1155*big r s a b c d < 10^21) : a+b+c+d ≤ 5 := by
  by_contra! he
  have h₀ := Nat.pow_le_pow_right (by decide : 0 < 1223) he
  have h₁ := Nat.pow_le_pow_left (by decide : 1223 ≤ 1327) b
  have h₂ := Nat.pow_le_pow_left (by omega : 1223 ≤ r) c
  have h₃ := Nat.pow_le_pow_left (by omega : 1223 ≤ s) d
  have h : 1223^6 ≤ big r s a b c d := by
    calc 1223^6 ≤ 1223^(a+b+c+d) := h₀
         _ = 1223^a*(1223^b*(1223^c*1223^d)) := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁ (Nat.mul_le_mul h₂ h₃))
  omega

private theorem square_upper {r s : ℕ} (lr : 1361 ≤ r) (rs : r < s) (su : s ≤ 3403) :
    squareSigma r s ≤ 2312*radical r s := by
  let A : ℕ := 2304*1224*1328
  have h := corners_sound (a:=⟨A,A,A,A⟩) (b:=⟨0,0,0,2312*1223*1327⟩)
    (by decide +kernel) lr (by omega) (by omega) su
  convert h using 1 <;> dsimp [val,A,squareSigma,radical] <;> ring

-- When one large prime is squared, the original squarefree number is a proper
-- divisor and therefore deficient. The correction to q times its divisor sum
-- is the divisor sum with that prime omitted.
private theorem twice_bound {q m u v : ℕ} (hq : 1223 ≤ q) (limit : u ≤ 2*(1155*m))
    (hu : u ≤ 2312*m) (hv : (q+1)*v=u) :
    q*u+v ≤ 2*(q*(1155*m))+2*m := by
  have h : v ≤ 2*m := by
    by_contra! bad
    have hmul := Nat.mul_le_mul (by omega : 1156 ≤ q+1) (by omega : 2*m+1 ≤ v)
    omega
  nlinarith only [Nat.mul_le_mul_left q limit,h]

set_option maxHeartbeats 2000000 in
private theorem exp_cases {r s a b c d : ℕ} (hr : r.Prime) (hs : s.Prime)
    (lr : 1361 ≤ r) (rs : r < s) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (budget : a+b+c+d ≤ 5) :
    (1155*big r s a b c d = 1155*radical r s ∧ 2304*sig r s a b c d = squareSigma r s) ∨
    ∃ q v : ℕ, 1223 ≤ q ∧ 1155*big r s a b c d = q*(1155*radical r s) ∧
      2304*sig r s a b c d = q*squareSigma r s+v ∧ (q+1)*v = squareSigma r s := by
  have hp : Nat.Prime 1223 := prime_1223
  have hp' : Nat.Prime 1327 := prime_1327
  have cases5 : (a=1 ∧ b=1 ∧ c=1 ∧ d=1) ∨ (a=2 ∧ b=1 ∧ c=1 ∧ d=1) ∨
      (a=1 ∧ b=2 ∧ c=1 ∧ d=1) ∨ (a=1 ∧ b=1 ∧ c=2 ∧ d=1) ∨ (a=1 ∧ b=1 ∧ c=1 ∧ d=2) := by omega
  rcases cases5 with h|h|h|h|h <;> obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  · left
    constructor <;> simp only [big,sig,radical,squareSigma,pow_one,sig_one hp,sig_one hp',sig_one hr,sig_one hs] <;> ring
  · right
    refine ⟨1223,2304*1328*(r+1)*(s+1),by omega,?_,?_,?_⟩ <;>
      simp only [big,sig,radical,squareSigma,pow_one,sig_one hp',sig_one hr,sig_one hs,sig_two hp] <;> ring
  · right
    refine ⟨1327,2304*1224*(r+1)*(s+1),by omega,?_,?_,?_⟩ <;>
      simp only [big,sig,radical,squareSigma,pow_one,sig_one hp,sig_one hr,sig_one hs,sig_two hp'] <;> ring
  · right
    refine ⟨r,2304*1224*1328*(s+1),by omega,?_,?_,?_⟩ <;>
      simp only [big,sig,radical,squareSigma,pow_one,sig_one hp,sig_one hp',sig_one hs,sig_two hr] <;> ring
  · right
    refine ⟨s,2304*1224*1328*(r+1),by omega,?_,?_,?_⟩ <;>
      simp only [big,sig,radical,squareSigma,pow_one,sig_one hp,sig_one hp',sig_one hr,sig_two hs] <;> ring

set_option maxHeartbeats 2000000 in
private theorem model_close {r s a b c d : ℕ} (hr : r.Prime) (hs : s.Prime)
    (rs : r < s) (rlo : 1329 ≤ r) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (bound : 1155*big r s a b c d < 10^21) (weird : (1155*big r s a b c d).Weird)
    (prim : ∀ z ∈ (1155*big r s a b c d).properDivisors, z.Deficient) : False := by
  let n := 1155*big r s a b c d
  let m := radical r s
  let u := squareSigma r s
  have lr := prime_gap hr rlo
  have posm : 0 < m := by dsimp [m,radical]; have := hr.pos; have := hs.pos; positivity
  have hn : sigma 1 n = 2304*sig r s a b c d := exact_sigma (by omega) rs hr hs _ _ _ _
  have ab := Nat.abundant_iff_sum_divisors.mp weird.1
  change 2*n < _ at ab
  rw [← sigma_one_apply,hn] at ab
  have su := last_bound lr hr hs (by dsimp only [n] at ab; omega : 2310*big r s a b c d < 2304*sig r s a b c d)
  have cap := square_upper lr rs su
  have h0 : sigma 1 (1155*m) = u := by
    have hh := exact_sigma (by omega) rs hr hs 1 1 1 1
    have hbig : big r s 1 1 1 1 = m := by simp [m,radical,big]; ring
    rw [hbig] at hh
    rw [hh]
    simp only [sig,pow_one,sig_one prime_1223,sig_one prime_1327,
      sig_one hr,sig_one hs,u,squareSigma]
    ring
  have hchoices := exp_cases hr hs lr rs ha hb hc hd (exponent_budget lr rs bound)
  have model : 1155*m ∣ n ∧ 1155*m ≤ n ∧ sigma 1 n ≤ 2*n+2*m := by
    rcases hchoices with ⟨he,hh⟩ | ⟨q,v,hq,he,hh,hv⟩
    · change n = 1155*m at he
      rw [hn,hh,he]; refine ⟨dvd_refl _,le_rfl,?_⟩; change squareSigma r s ≤ 2*(1155*m)+2*m
      change squareSigma r s ≤ 2312*m at cap
      omega
    · change n = q*(1155*m) at he
      have hp : 1155*m < n := by rw [he]; nlinarith only [Nat.mul_le_mul_right (1155*m) (show 2≤q by omega),posm]
      have hdiv : 1155*m ∣ n := he.symm ▸ dvd_mul_left _ _
      have hdef := prim _ (Nat.mem_properDivisors.mpr ⟨hdiv,hp⟩)
      have limit : u ≤ 2*(1155*m) := by
        rw [← h0,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
        unfold Nat.Deficient at hdef
        omega
      exact ⟨hdiv,hp.le,by rw [hn,hh,he]; exact twice_bound hq limit cap hv⟩
  let E := sigma 1 n-2*n
  have hab : 2*n < sigma 1 n := hn ▸ ab
  have hE : 2*n+E = sigma 1 n := by dsimp only [E]; omega
  have hupper : E ≤ 2*m := by omega
  have hmOdd : Odd (big r s a b c d) := (show Odd 1223 by decide).pow.mul
      (((show Odd 1327 by decide).pow).mul (((hr.odd_of_ne_two (by omega)).pow).mul
        ((hs.odd_of_ne_two (by omega)).pow)))
  obtain ⟨k,hk⟩ := hmOdd
  have hmod : E%12 = 6 := by
    have hsn : sigma 1 n = 12*(192*sig r s a b c d) := by rw [hn]; ring
    have h2 : 2*n=12*(192*(2*k+1)+k)+6 := by dsimp only [n]; rw [hk]; ring
    omega
  obtain ⟨z,hz,he⟩ := represented hr hs rs lr su hmod (by convert hupper using 1 <;> dsimp [m,radical] <;> ring)
  have sub : z ⊆ n.properDivisors := by
    intro x hx
    have hx0 := hz x hx
    have eqc : core*r*s = 1155*m := by dsimp [core,m,radical]; ring
    have hxn : x ∣ n := (eqc ▸ hx0).trans model.1
    have hle : x ≤ E := he ▸ Finset.single_le_sum (f:=fun i : ℕ => i) (fun i _ => Nat.zero_le i) hx
    exact Nat.mem_properDivisors.mpr ⟨hxn,by omega⟩
  apply weird.2
  refine ⟨by change 0 < n; omega,n.properDivisors \ z,Finset.sdiff_subset,?_⟩
  have nunion := Finset.sdiff_union_of_subset sub
  have split : ∑ x ∈ n.properDivisors \ z, x + ∑ x ∈ z, x = ∑ x ∈ n.properDivisors, x := by
    rw [← Finset.sum_union disjoint_sdiff_self_left, nunion]
  have sum := Nat.sum_divisors_eq_sum_properDivisors_add_self (n:=n)
  rw [← sigma_one_apply] at sum
  omega

private theorem two_rows : ∀ {l : List (ℕ × ℕ)}, l.length = 2 →
    ∃ r c s d : ℕ, l = [(r,c),(s,d)]
  | [(r,c),(s,d)], _ => ⟨r,c,s,d,rfl⟩
  | [], h => by simp at h
  | [_], h => by simp at h
  | _ :: _ :: _ :: _, h => by simp only [List.length_cons] at h; omega

end OMA.Weird1223

open OMA.Weird1223 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H1_R2_H3_R1_H4_R1_H4_R1.H3 := by
  intro xs ys ⟨hx,hy,hl⟩ _ n hn hw hp
  obtain ⟨⟨p₀,e₀⟩,xs0,h0,hsx0,rfl⟩ := List.forall₂_cons_left_iff.mp hx
  obtain ⟨⟨p₁,e₁⟩,xs1,h1,hsx1,rfl⟩ := List.forall₂_cons_left_iff.mp hsx0
  obtain ⟨⟨p₂,e₂⟩,xs2,h2,hsx2,rfl⟩ := List.forall₂_cons_left_iff.mp hsx1
  obtain ⟨⟨p₃,e₃⟩,xs3,h3,hsx3,rfl⟩ := List.forall₂_cons_left_iff.mp hsx2
  obtain ⟨⟨p₄,a⟩,xs4,h4,hsx4,rfl⟩ := List.forall₂_cons_left_iff.mp hsx3
  obtain ⟨⟨p₅,b⟩,xs5,h5,hsx5,rfl⟩ := List.forall₂_cons_left_iff.mp hsx4
  obtain rfl := List.forall₂_nil_left_iff.mp hsx5
  obtain ⟨_,rfl,_,ht⟩ := h0
  obtain rfl := ht rfl
  obtain ⟨_,rfl,_,ht⟩ := h1
  obtain rfl := ht rfl
  obtain ⟨_,rfl,_,ht⟩ := h2
  obtain rfl := ht rfl
  obtain ⟨_,rfl,_,ht⟩ := h3
  obtain rfl := ht rfl
  obtain ⟨_,rfl,ha,_⟩ := h4
  obtain ⟨_,rfl,hb,_⟩ := h5
  obtain ⟨r,c,s,d,rfl⟩ := two_rows hl
  simp only [List.foldr] at hy
  obtain ⟨rl,_,hr,_,hc,rs,_,hs,_,hd,_⟩ := hy
  have he : n = 1155*big r s a b c d := by simp [n,big,List.prod_cons]; ring
  rw [he] at hn hw hp
  exact model_close hr hs (by omega) rl ha hb hc hd hn hw hp
