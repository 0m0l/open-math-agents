import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Tactic

/-!
# A249609. Column 21 works for the twelve remaining classes in H1

The parent reduction by arod19 relates every exponent in a class to
one representative through its period lemma. For the twelve representatives
we divide the falling products in base two, alternating strings of constant
bits with the 65-bit coefficients from the parent. Remove common factors
and reuse a digit cycle whenever two starts are shifts of each other.
The certificate checks every segment and every shift.

The long division and path lemmas below adapt the H3 proof by
AlexZander-666 (Apache-2.0), including the earlier XOR parity argument.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/66a49c1dae1c9c8ec01c493eed628496c117d0a5/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.lean (Apache-2.0)
namespace PascalDozen

open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1
open private OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.falling21 from OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

private noncomputable def wt (n : ℕ) := (Nat.digits 2 n).count 1

/-- 汉明重量的二进制低位拆分引理。 -/
private lemma half (n : ℕ) : wt n = wt (n / 2) + n % 2 := by
  have h := count_ones_append (n / 2) 1 (n % 2) (by simpa using Nat.mod_lt n (by decide : 0 < 2))
  rw [pow_one, Nat.div_add_mod'] at h
  change wt n = wt (n / 2) + wt (n % 2) at h
  rw [h]
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with e | e <;> rw [e] <;> rfl

/-- 按位异或保持汉明重量奇偶性之和。 -/
private lemma xorParity (a b : ℕ) : wt (a ^^^ b) % 2 = (wt a + wt b) % 2 := by
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases hn : n = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst_vars; rfl
    have hh := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
    have ha := half a
    have hb := half b
    have hab := half (a ^^^ b)
    rw [Nat.xor_div_two] at hab
    have hm := Nat.xor_mod_two_eq (m := a) (n := b)
    omega

private noncomputable def state (d n : ℕ) : ℕ × ℕ := (n % d, wt (n / d) % 2)
private noncomputable def run (d a w : ℕ) := state d (a * 2^w)

private theorem appendState {d n r p w c : ℕ} (hd : 0 < d) (hc : c < 2^w)
    (hs : state d n = (r,p)) :
    state d (n*2^w+c) =
      ((r*2^w+c)%d, (p + wt ((r*2^w+c)/d))%2) := by
  have hr : n%d = r := congrArg Prod.fst hs
  have hp : wt (n/d)%2 = p := congrArg Prod.snd hs
  subst r p
  have he : n*2^w+c = (n%d*2^w+c) + (n/d*2^w)*d := by
    calc
      _ = (n%d+d*(n/d))*2^w+c := by rw [Nat.mod_add_div]
      _ = _ := by ring
  have hv : (n%d*2^w+c)/d < 2^w := by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    have h := Nat.mul_le_mul_right (2^w) (Nat.succ_le_of_lt (Nat.mod_lt n hd))
    rw [Nat.succ_mul] at h
    nlinarith only [h,hc]
  unfold state
  rw [he, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hd, Nat.add_comm _ (n/d*2^w)]
  have h := count_ones_append (n/d) w _ hv
  change wt _ = wt _ + wt _ at h
  rw [h, Nat.mod_add_mod]

private theorem chain {d a w b p u c q : ℕ} (hd : 0 < d)
    (h : run d a w = (b,p)) (k : run d b u = (c,q)) :
    run d a (w+u) = (c,(p+q)%2) := by
  have hr : (b*2^u)%d = c := congrArg Prod.fst k
  have hp : wt ((b*2^u)/d)%2 = q := congrArg Prod.snd k
  have hh := appendState (w := u) (c := 0) hd (by positivity) h
  simpa only [run, pow_add, ← Nat.mul_assoc, Nat.add_zero, hr, ← hp, Nat.add_mod_mod] using hh

private theorem interval {d a l pc u b p v c q e k out : ℕ} (hd : 0 < d)
    (cycle : run d a l = (a,pc)) (start : run d a u = (b,p)) (stop : run d a v = (c,q))
    (he : u+e = k*l+v) (ho : (k*pc+q+p)%2 = out) :
    run d b e = (c,out) := by
  have rep (j : ℕ) : run d a (j*l+v) = (c,(j*pc+q)%2) := by
    induction j with
    | zero =>
      have hq : wt ((a*2^v)/d)%2 = q := congrArg Prod.snd stop
      simpa [← hq] using stop
    | succ j ih =>
      rw [Nat.succ_mul, show j*l+l+v = l+(j*l+v) by omega]
      rw [chain hd cycle ih, Nat.succ_mul]
      congr 1
      omega
  obtain ⟨⟨x,y⟩, hxy⟩ := Exists.intro (run d b e) rfl
  have hj := chain hd start hxy
  rw [he, rep] at hj
  have hx := congrArg Prod.fst hj
  have hy := congrArg Prod.snd hj
  have hym : wt ((b*2^e)/d)%2 = y := congrArg Prod.snd hxy
  dsimp only at hx hy
  rw [hxy, ← hx]
  congr 1
  omega

private theorem scaleRun {d a w r p : ℕ} (g : ℕ) (hg : 0 < g)
    (h : run d a w = (r,p)) : run (g*d) (g*a) w = (g*r,p) := by
  simpa only [run, state, Nat.mul_assoc, Nat.mul_mod_mul_left, Nat.mul_div_mul_left _ _ hg]
    using congrArg (fun s : ℕ × ℕ ↦ (g*s.1,s.2)) h

/-- Fold a power-of-two bit width in half at each iteration. -/
private noncomputable def folded : ℕ → ℕ → ℕ
  | 0, n => wt n % 2
  | j+1, n =>
    let k := 1 <<< j
    folded j ((n >>> k) ^^^ (n &&& ((1 <<< k)-1)))

private theorem folded_spec (j n : ℕ) : folded j n = wt n % 2 := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    simp only [folded, ih, Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow,
      Nat.and_two_pow_sub_one_eq_mod, xorParity]
    have h := count_ones_append (n / 2^(2^j)) (2^j) (n % 2^(2^j)) (Nat.mod_lt _ (by positivity))
    rw [Nat.div_add_mod'] at h
    exact congrArg (· % 2) h.symm

private noncomputable def blocks (d q m : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, x => (a, folded 20 x)
  | j+1, a, x =>
    let v := a*m
    blocks d q m j (v%d) (x ^^^ (a*q+v/d))

private theorem blocks_spec (d w : ℕ) (hd : 0 < d) (j a x : ℕ) (ha : a < d) :
    blocks d (2^w/d) (2^w%d) j a x =
      ((a*2^(j*w))%d, (wt x + wt ((a*2^(j*w))/d))%2) := by
  induction j generalizing a x with
  | zero => simp [blocks, folded_spec, ha, Nat.mod_eq_of_lt, Nat.div_eq_of_lt, wt]
  | succ j ih =>
    let v := a*(2^w%d)
    have hv : a*2^w = v + a*(2^w/d)*d := by
      dsimp [v]
      conv_lhs => rw [← Nat.mod_add_div (2^w) d]
      ring
    have hr : (a*2^w)%d = v%d := by rw [hv, Nat.add_mul_mod_self_right]
    have hq : (a*2^w)/d = a*(2^w/d)+v/d := by rw [hv, Nat.add_mul_div_right _ _ hd, Nat.add_comm]
    have h1 : run d a w = (v%d, wt (a*(2^w/d)+v/d)%2) := by simp only [run,state,hr,hq]
    have hj := chain (c := (v%d*2^(j*w))%d) (q := wt ((v%d*2^(j*w))/d)%2) hd h1 rfl
    rw [show w+j*w = (j+1)*w by rw [Nat.succ_mul,Nat.add_comm]] at hj
    have he1 := congrArg Prod.fst hj
    have he2 := congrArg Prod.snd hj
    change (a*2^((j+1)*w))%d = _ at he1
    change wt ((a*2^((j+1)*w))/d)%2 = _ at he2
    simp only [blocks, ih _ _ (Nat.mod_lt _ hd)]
    rw [he1]
    congr 1
    have hxor := xorParity x (a*(2^w/d)+v/d)
    change (wt (x ^^^ (a*(2^w/d)+v/d)) + wt ((v%d*2^(j*w))/d))%2 = _
    omega

private noncomputable def checkSegment (d a e : ℕ) : ℕ × ℕ :=
  let base := (1 : ℕ) <<< 1048576
  let s := blocks d (base/d) (base%d) (e/1048576) a 0
  let n := s.1 <<< (e%1048576)
  (n%d,(s.2+folded 20 (n/d))%2)

private theorem segment {d a e r p : ℕ} (hd : 0 < d) (ha : a < d)
    (h : checkSegment d a e = (r,p)) : run d a e = (r,p) := by
  rw [← h]
  unfold checkSegment
  simp only [Nat.shiftLeft_eq, Nat.one_mul, blocks_spec d 1048576 hd _ _ _ ha, folded_spec,
    show wt 0 = 0 by rfl, Nat.zero_add]
  conv_lhs => rw [← Nat.div_add_mod' e 1048576]
  simpa only [Nat.add_mod_mod] using (chain (d := d) (a := a) (w := e/1048576*1048576) (u := e%1048576) hd rfl rfl)

private def word (w : ℕ) (xs : List (Bool × ℕ)) : ℕ :=
  xs.foldr (fun s n ↦ (n*2^w + (if s.1 then 2^w-1 else 0))*2^65+s.2) 0

private theorem readWord {d w c r p z v s t : ℕ} {xs : List (Bool × ℕ)} {b : Bool}
    (hd : 0 < d) (hc : c < 2^65) (prev : state d (word w xs) = (r,p))
    (bits : run d (r+b.toNat) w = (z,v)) (hz : b.toNat ≤ z)
    (last : state d ((z-b.toNat)*2^65+c) = (s,t)) :
    state d (word w ((b,c)::xs)) = (s,(p+v+t)%2) := by
  let B := 2^w
  let pad := if b then B-1 else 0
  have hB : 0 < B := Nat.two_pow_pos _
  have hpad : pad < 2^w := by cases b <;> simp [pad,B]
  have he : r*B+pad = (r+b.toNat)*B-b.toNat := by
    cases b <;> simp [pad, Nat.add_mul]
    omega
  let N := (r+b.toNat)*B
  have hr : N%d = z := congrArg Prod.fst bits
  have hp : wt (N/d)%2 = v := congrArg Prod.snd bits
  have hh : N-b.toNat = (z-b.toNat)+(N/d)*d := by
    have h := Nat.div_add_mod' N d
    rw [hr] at h
    omega
  have hlt : z-b.toNat < d := by have := Nat.mod_lt N hd; omega
  have h1 := appendState hd hpad prev
  change state d (word w xs*B+pad) = ((r*B+pad)%d,(p+wt ((r*B+pad)/d))%2) at h1
  rw [he, hh, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_right _ _ hd,
    Nat.div_eq_of_lt hlt, Nat.zero_add] at h1
  have h2 := appendState hd hc h1
  have hs : ((z-b.toNat)*2^65+c)%d = s := congrArg Prod.fst last
  have ht : wt (((z-b.toNat)*2^65+c)/d)%2 = t := congrArg Prod.snd last
  change state d ((word w xs*B+pad)*2^65+c) = _
  rw [h2,hs]
  congr 1
  omega

private def column21 : List (Bool × ℕ) := [(false, 0), (false, 2432902008176640000), (true, 28140540110657503232), (false, 13803759753640703999), (true, 24022556902268114432), (false, 8037811822645051775), (true, 33293508629471496032), (false, 1206647803780373359), (true, 36582154504257712592), (false, 63030812099294895), (true, 36883345847553591782), (false, 1307535010540394), (true, 36893352562236203702), (false, 11310276995380), (true, 36893487391307918732), (false, 40171771629), (true, 36893488145746822412), (false, 53327945), (true, 36893488147417846382), (false, 20614), (true, 36893488147419103022), (false, 0)]

private theorem expand21 (w : ℕ) : word w column21 = (2^(w+65)).descFactorial 21 := by
  rw [pow_add]
  exact OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.falling21 (2^w) (2^65) (by positivity) (by decide)

private abbrev Point := ℕ × ℕ × ℕ
private abbrev edge (d : ℕ) (s t : Point) : Prop :=
  s.1 ≤ t.1 ∧ s.2.1 < d ∧ t.2.2 < 2 ∧
    checkSegment d s.2.1 (t.1-s.1) = (t.2.1,(s.2.2+t.2.2)%2)

private inductive Path (d : ℕ) : Point → List Point → Prop where
  | nil (s) : Path d s []
  | cons {s t ts} : edge d s t → Path d t ts → Path d s (t::ts)

private theorem locate {d a : ℕ} (hd : 0 < d) {s : Point} {ts : List Point} (h : Path d s ts)
    (hs : run d a s.1 = s.2) (z : Point) (hz : z ∈ s::ts) : run d a z.1 = z.2 := by
  induction h with
  | nil s =>
    obtain rfl := List.mem_singleton.mp hz
    exact hs
  | @cons s t ts hh _ ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hs
    rcases hh with ⟨hle, hlt, hpar, he⟩
    apply ih _ hz
    obtain ⟨u,b,p⟩ := s
    obtain ⟨v,c,q⟩ := t
    dsimp only at hs hle hlt hpar he ⊢
    have hj := chain hd hs (segment hd hlt he)
    rw [Nat.add_sub_of_le hle] at hj
    rw [hj]
    congr 1
    omega

private def pick (a : ℕ) (xs : List Point) (i : ℕ) : Point :=
  ((0,a,0)::xs).getD i (0,a,0)

private theorem pick_mem (a : ℕ) (xs : List Point) (i : ℕ) :
    pick a xs i ∈ (0,a,0)::xs := by
  unfold pick
  by_cases hi : i < ((0,a,0)::xs : List Point).length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : ((0,a,0)::xs : List Point).length ≤ i)]

private theorem arc {d a : ℕ} {xs : List Point} (h : Path d (0,a,0) xs) (i j k e p : ℕ)
    (hd : 0 < d) (ha : a < d) (endOk : (pick a xs xs.length).2.1 = a)
    (width : (pick a xs i).1+e = k*(pick a xs xs.length).1+(pick a xs j).1)
    (par : (k*(pick a xs xs.length).2.2+(pick a xs j).2.2+(pick a xs i).2.2)%2=p) :
    run d (pick a xs i).2.1 e = ((pick a xs j).2.1,p) := by
  have initial : run d a 0 = (a,0) := by simp [run,state,Nat.mod_eq_of_lt ha,Nat.div_eq_of_lt ha,wt]
  have atIndex (v : ℕ) := locate hd h initial _ (pick_mem a xs v)
  have cyc := atIndex xs.length
  rw [show (pick a xs xs.length).2 = (a,(pick a xs xs.length).2.2) by exact congrArg (fun n ↦ (n,(pick a xs xs.length).2.2)) endOk] at cyc
  exact interval hd cyc (atIndex i) (atIndex j) width par

private theorem zeroRun (d w : ℕ) : run d 0 w = (0,0) := by simp [run,state,wt]
private theorem emptyWord (d w : ℕ) : state d (word w []) = (0,0) := by simp [word,state,wt]

private theorem certified {d a : ℕ} {xs : List Point} (path : Path d (0,a,0) xs)
    (i j k e p g : ℕ) (hd : 0 < d := by decide) (ha : a < d := by decide)
    (hg : 0 < g := by decide) (hc : (pick a xs xs.length).2.1 = a := by decide)
    (hw : (pick a xs i).1+e = k*(pick a xs xs.length).1+(pick a xs j).1 := by decide)
    (hp : (k*(pick a xs xs.length).2.2+(pick a xs j).2.2+(pick a xs i).2.2)%2=p := by decide) :
    run (g*d) (g*(pick a xs i).2.1) e = (g*(pick a xs j).2.1,p) :=
  scaleRun g hg (arc path i j k e p hd ha hc hw hp)

private theorem nextDigit {d w r p z v : ℕ} {xs : List (Bool × ℕ)}
    (b : Bool) (c s t : ℕ) (prev : state d (word w xs) = (r,p))
    (bits : run d (r+b.toNat) w = (z,v)) (hd : 0 < d := by decide)
    (hc : c < 2^65 := by decide) (hz : b.toNat ≤ z := by decide)
    (ht : state d ((z-b.toNat)*2^65+c) = (s,t) := by decide +kernel) :
    state d (word w ((b,c)::xs)) = (s,(p+v+t)%2) :=
  readWord hd hc prev bits hz ht

private theorem finish21 {w r p : ℕ} (h : state 194896477400625 (word w column21) = (r,p))
    (hp : p = 0) : (Nat.digits 2 ((2^(w+65)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have ht : wt (word w column21 / 194896477400625) % 2 = p := congrArg Prod.snd h
  rw [expand21, hp] at ht
  exact ht

private def points0 : List Point := [
  (18325920,150080946090076,0), (33634920,57273099708826,0), (64252920,66553884346951,1),
  (94870920,75834668985076,1), (125488920,85115453623201,1), (140797920,187204084642576,1),
  (156106920,94396238261326,1), (186724920,103677022899451,1), (217342920,112957807537576,1),
  (232651920,20149961156326,0), (263269920,29430745794451,1), (293887920,38711530432576,0),
  (321489000,1,1)]

set_option maxRecDepth 4096 in
private theorem orbit0 : Path 194896477400625 (0,1,0) points0 := by
  unfold points0
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points1 : List Point := [
  (15309000,152060481047297,1), (18325920,25037668655822,1), (33634920,173530222865822,1),
  (45927000,59252634666047,0), (48943920,127126299675197,1), (76545000,161341265685422,1),
  (94870920,182811007503947,0), (107163000,68533419304172,0), (110179920,136407084313322,1),
  (122472000,22129496113547,0), (125488920,90003161122697,0), (137781000,170622050323547,1),
  (168399000,77814203942297,1), (171415920,145687868951447,1), (186724920,99283945760822,1),
  (199017000,179902834961672,1), (214326000,133498911771047,0), (232651920,154968653589572,1),
  (244944000,40691065389797,1), (247960920,108564730398947,1), (263269920,62160807208322,1),
  (275562000,142779696409172,1), (293887920,164249438227697,0), (321489000,3567926837297,1)]

set_option maxRecDepth 4096 in
private theorem orbit1 : Path 194896477400625 (0,3567926837297,0) points1 := by
  unfold points1
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points2 : List Point := [
  (3016920,35221893611873,0), (15309000,51283439262023,0), (33634920,63064247526248,0),
  (64252920,25941108973748,1), (76545000,42002654623898,1), (91854000,23441085347648,1),
  (94870920,53783462888123,1), (107163000,4879516071398,1)]

set_option maxRecDepth 4096 in
private theorem orbit2 : Path 64965492466875 (0,4879516071398,0) points2 := by
  unfold points2
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points3 : List Point := [
  (3016920,41409083370623,0), (15309000,57470629020773,0), (18325920,22847514094373,0),
  (45927000,20347490468273,1), (48943920,50689868008748,1), (64252920,32128298732498,0),
  (76545000,48189844382648,0), (107163000,11066705830148,1)]

set_option maxRecDepth 4096 in
private theorem orbit3 : Path 64965492466875 (0,11066705830148,0) points3 := by
  unfold points3
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points4 : List Point := [
  (3016920,47596273129373,1), (15309000,63657818779523,1), (18325920,29034703853123,1),
  (30618000,45096249503273,0), (33634920,10473134576873,0), (64252920,38315488491248,1),
  (76545000,54377034141398,1), (107163000,17253895588898,1)]

set_option maxRecDepth 4096 in
private theorem orbit4 : Path 64965492466875 (0,17253895588898,0) points4 := by
  unfold points4
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points5 : List Point := [
  (7654500,8817245067062,0), (10671420,248391924212,0), (15309000,6087602526437,0),
  (33634920,3523962972962,1), (38272500,9363173575187,1), (45927000,6633531034562,0),
  (48943920,9529176562337,0), (56598420,6799534021712,0), (64252920,4069891481087,1),
  (68890500,9909102083312,1), (71907420,1340248940462,1), (76545000,7179459542687,1),
  (84199500,4449817002062,1), (87216420,7345462529837,0), (94870920,4615819989212,1),
  (99508500,10455030591437,0), (122472000,2266102969562,1), (130126500,11000959099562,0),
  (133143420,2432105956712,1), (137781000,8271316558937,0), (140797920,11166962086712,1),
  (148452420,8437319546087,1), (156106920,5707677005462,0), (160744500,82388937062,0)]

set_option maxRecDepth 4096 in
private theorem orbit5 : Path 11464498670625 (0,82388937062,0) points5 := by
  unfold points5
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points6 : List Point := [
  (10671420,7403086460564,1), (15309000,11100760015139,1), (33634920,851944363064,1),
  (38272500,4549617917639,1), (45927000,10008902998889,1), (56598420,5765300936189,0),
  (61236000,9462974490764,1), (76545000,8917045982639,0), (79561920,10678657509314,1),
  (91854000,8371117474514,0), (99508500,2365903885139,1), (102525420,4127515411814,0),
  (107163000,7825188966389,1), (122472000,7279260458264,0), (125488920,9040871984939,0),
  (137781000,6733331950139,1), (145435500,728118360764,1), (148452420,2489729887439,1),
  (160744500,182189852639,1)]

set_option maxRecDepth 4096 in
private theorem orbit6 : Path 11464498670625 (0,182189852639,0) points6 := by
  unfold points6
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points7 : List Point := [
  (7654500,6172652501014,1), (15309000,10540080566014,1), (18325920,4330613352064,0),
  (30618000,7810438025389,0), (41289420,5968398876439,1), (53581500,9448223549764,1),
  (64252920,7606184400814,1), (68890500,6718581009139,0), (76545000,11086009074139,1),
  (84199500,3988938468514,1), (87216420,9243969925189,0), (91854000,8356366533514,1),
  (107163000,5626723992889,0), (110179920,10881755449564,1), (114817500,9994152057889,1),
  (133143420,1055042303314,1), (153090000,8902295041639,0), (156106920,2692827827689,0),
  (160744500,1805224436014,1)]

set_option maxRecDepth 4096 in
private theorem orbit7 : Path 11464498670625 (0,1805224436014,0) points7 := by
  unfold points7
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points8 : List Point := [
  (3016920,2244634080833,0), (10671420,60920048333,0), (15309000,3409123682108,1),
  (33634920,1152777064583,0), (38272500,679481141483,1), (45927000,2317266665858,0),
  (48943920,606848556458,1), (53581500,133552633358,1)]

set_option maxRecDepth 4096 in
private theorem orbit8 : Path 3821499556875 (0,133552633358,0) points8 := by
  unfold points8
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points9 : List Point := [
  (3016920,2426610250208,0), (7654500,1953314327108,0), (10671420,242896217708,0),
  (30618000,3045171343358,1), (33634920,1334753233958,0), (38272500,861457310858,0),
  (41289420,2972538758333,0), (53581500,315528802733,1)]

set_option maxRecDepth 4096 in
private theorem orbit9 : Path 3821499556875 (0,315528802733,0) points9 := by
  unfold points9
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points10 : List Point := [
  (7654500,2135290496483,1), (15309000,3773076020858,0), (18325920,2062657911458,0),
  (25980420,3700443435833,1), (33634920,1516729403333,0), (41289420,3154514927708,1),
  (45927000,2681219004608,0), (53581500,497504972108,1)]

set_option maxRecDepth 4096 in
private theorem orbit10 : Path 3821499556875 (0,497504972108,0) points10 := by
  unfold points10
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points11 : List Point := [
  (465420,688102307723,0), (5103000,740272075373,0), (7654500,1104224414123,0),
  (8119920,506126138348,1), (10206000,194343567248,1), (13222920,1234030815848,1),
  (15774420,324149968973,1), (17860500,12367397873,0)]

set_option maxRecDepth 4096 in
private theorem orbit11 : Path 1273833185625 (0,12367397873,0) points11 := by
  unfold points11
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points12 : List Point := [
  (3016920,1112713369598,1), (5568420,202832522723,0), (10206000,255002290373,0),
  (10671420,930737200223,0), (12757500,618954629123,0), (13222920,20856353348,0),
  (15309000,982906967873,1), (17860500,73026120998,0)]

set_option maxRecDepth 4096 in
private theorem orbit12 : Path 1273833185625 (0,73026120998,0) points12 := by
  unfold points12
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points13 : List Point := [
  (465420,1176566818642,0), (2551500,455995692367,0), (3016920,266685971767,1),
  (5103000,819948031117,0), (5568420,630638310517,0), (7654500,1183900369867,0),
  (8119920,994590649267,0), (10206000,274019522992,0), (10671420,84709802392,1),
  (12757500,637971861742,1), (13222920,448662141142,0), (15309000,1001924200492,0),
  (15774420,812614479892,0), (17860500,92043353617,1)]

set_option maxRecDepth 4096 in
private theorem orbit13 : Path 1273833185625 (0,92043353617,0) points13 := by
  unfold points13
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points14 : List Point := [
  (465420,809419753973,0), (5103000,861589521623,1), (7654500,1225541860373,1),
  (10671420,991395923348,1), (12757500,679613352248,0), (13222920,81515076473,1),
  (15774420,445467415223,1), (17860500,133684844123,0)]

set_option maxRecDepth 4096 in
private theorem orbit14 : Path 1273833185625 (0,133684844123,0) points14 := by
  unfold points14
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points15 : List Point := [
  (465420,80437643719,0), (2551500,315860156044,1), (3016920,262413813094,1),
  (5103000,497836325419,1), (5568420,444389982469,1), (7654500,679812494794,0),
  (8119920,626366151844,0), (10206000,861788664169,0), (10671420,808342321219,0),
  (12757500,1043764833544,0), (13222920,990318490594,1), (15309000,1225741002919,1),
  (15774420,1172294659969,1), (17860500,133883986669,1)]

set_option maxRecDepth 4096 in
private theorem orbit15 : Path 1273833185625 (0,133883986669,0) points15 := by
  unfold points15
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points16 : List Point := [
  (3016920,507235312246,1), (10671420,717207815371,0), (18325920,45295805371,1),
  (22963500,648127565671,0), (33634920,465240811621,0), (45927000,396160561921,0),
  (48943920,3301304746,1), (64252920,423246310996,1), (68890500,144193558171,0),
  (79561920,843191317246,1), (87216420,171279307246,1), (91854000,774111067546,0),
  (94870920,381251810371,0), (102525420,591224313496,0), (110179920,801196816621,0),
  (114817500,522144063796,0), (117834420,129284806621,0), (137781000,270177060046,1),
  (160744500,18210056296,0)]

set_option maxRecDepth 4096 in
private theorem orbit16 : Path 881884513125 (0,18210056296,0) points16 := by
  unfold points16
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points17 : List Point := [
  (7654500,93209627261,0), (18325920,274061508086,0), (22963500,261187629761,1),
  (45927000,219193129136,1), (53581500,9220626011,1)]

set_option maxRecDepth 4096 in
private theorem orbit17 : Path 293961504375 (0,9220626011,0) points17 := by
  unfold points17
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points18 : List Point := [
  (7654500,107207794136,0), (25980420,78087171836,1), (38272500,149202294761,0),
  (45927000,233191296011,1), (53581500,23218792886,1)]

set_option maxRecDepth 4096 in
private theorem orbit18 : Path 293961504375 (0,23218792886,0) points18 := by
  unfold points18
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points19 : List Point := [
  (10671420,106829220667,1), (18325920,148823721292,1), (25980420,190818221917,1),
  (48943920,22840219417,0), (53581500,30233541892,0)]

set_option maxRecDepth 4096 in
private theorem orbit19 : Path 293961504375 (0,30233541892,0) points19 := by
  unfold points19
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points20 : List Point := [
  (15309000,205194962261,0), (30618000,79211460386,0), (33634920,176074339961,0),
  (38272500,163200461636,1), (53581500,37216959761,1)]

set_option maxRecDepth 4096 in
private theorem orbit20 : Path 293961504375 (0,37216959761,0) points20 := by
  unfold points20
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points21 : List Point := [
  (3016920,162821888167,0), (18325920,246810889417,1), (33634920,36838386292,0),
  (48943920,120827387542,1), (53581500,128220710017,0)]

set_option maxRecDepth 4096 in
private theorem orbit21 : Path 293961504375 (0,128220710017,0) points21 := by
  unfold points21
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points22 : List Point := [
  (18325920,50836553167,1), (25980420,92831053792,0), (33634920,134825554417,1),
  (41289420,176820055042,1), (53581500,226207878142,0)]

set_option maxRecDepth 4096 in
private theorem orbit22 : Path 293961504375 (0,226207878142,0) points22 := by
  unfold points22
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points23 : List Point := [
  (283500,44103599251,0), (465420,123054421201,0), (748920,21956549326,0),
  (850500,124981896751,1), (1134000,23884024876,1), (1315920,102834846826,0),
  (1882920,42176123701,1), (1984500,3664450501,1)]

set_option maxRecDepth 4096 in
private theorem orbit23 : Path 141537020625 (0,3664450501,0) points23 := by
  unfold points23
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points24 : List Point := [
  (465420,129794279326,1), (567000,91282606126,0), (1032420,69135556201,1),
  (1315920,109574704951,1), (1417500,71063031751,0), (1599420,8476833076,0),
  (1701000,111502180501,0), (1984500,10404308626,1)]

set_option maxRecDepth 4096 in
private theorem orbit24 : Path 141537020625 (0,10404308626,0) points24 := by
  unfold points24
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points25 : List Point := [
  (181920,116314563076,0), (465420,15216691201,1), (1032420,96094988701,0),
  (1134000,57583315501,0), (1315920,136534137451,1), (1417500,98022464251,0),
  (1701000,138461613001,1), (1984500,37363741126,1)]

set_option maxRecDepth 4096 in
private theorem orbit25 : Path 141537020625 (0,37363741126,0) points25 := by
  unfold points25
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points26 : List Point := [
  (3016920,87328167653,0), (5568420,73330000778,1), (7654500,56351708678,1),
  (8119920,59331833903,0), (10206000,42353541803,1), (10671420,45333667028,1),
  (15309000,14357208053,0), (17860500,359041178,0)]

set_option maxRecDepth 4096 in
private theorem orbit26 : Path 97987168125 (0,359041178,0) points26 := by
  unfold points26
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points27 : List Point := [
  (465420,8005222028,0), (2551500,89014098053,1), (5103000,75015931178,0),
  (5568420,77996056403,1), (7654500,61017764303,1), (10671420,49999722653,0),
  (13222920,36001555778,0), (17860500,5025096803,0)]

set_option maxRecDepth 4096 in
private theorem orbit27 : Path 97987168125 (0,5025096803,0) points27 := by
  unfold points27
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points28 : List Point := [
  (465420,12671277653,0), (3016920,96660278903,0), (7654500,65683819928,1),
  (8119920,68663945153,1), (10206000,51685653053,0), (12757500,37687486178,1),
  (15774420,26669444528,1), (17860500,9691152428,0)]

set_option maxRecDepth 4096 in
private theorem orbit28 : Path 97987168125 (0,9691152428,0) points28 := by
  unfold points28
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points29 : List Point := [
  (465420,64753920521,1), (2551500,60061167071,0), (3016920,8761253021,0),
  (5568420,50755753646,1), (7654500,46063000196,0), (13222920,78752087396,1),
  (15309000,74059333946,0), (17860500,18066666446,1)]

set_option maxRecDepth 4096 in
private theorem orbit29 : Path 97987168125 (0,18066666446,0) points29 := by
  unfold points29
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points30 : List Point := [
  (2551500,78725389571,0), (3016920,27425475521,0), (5568420,69419976146,0),
  (7654500,64727222696,1), (12757500,50729055821,1), (13222920,97416309896,0),
  (15774420,41423642396,1), (17860500,36730888946,1)]

set_option maxRecDepth 4096 in
private theorem orbit30 : Path 97987168125 (0,36730888946,0) points30 := by
  unfold points30
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points31 : List Point := [
  (465420,88084198646,0), (2551500,83391445196,1), (3016920,32091531146,0),
  (8119920,18093364271,0), (12757500,55395111446,1), (13222920,4095197396,1),
  (15309000,97389612071,0), (17860500,41396944571,1)]

set_option maxRecDepth 4096 in
private theorem orbit31 : Path 97987168125 (0,41396944571,0) points31 := by
  unfold points31
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points32 : List Point := [
  (22680,12223022794,1), (45360,3973436449,0), (68040,14972884909,1),
  (90720,6723298564,1), (113400,17722747024,0), (136080,9473160679,0),
  (136560,12295004704,0), (158760,1223574334,0)]

set_option maxRecDepth 4096 in
private theorem orbit32 : Path 19249034805 (0,1223574334,0) points32 := by
  unfold points32
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points33 : List Point := [
  (480,5777657824,1), (2520,6918647674,0), (3000,1194554299,1),
  (5040,2335544149,1), (5520,7305358999,0), (7560,8446348849,1),
  (8040,2722255474,1), (10080,3863245324,1), (10560,8833060174,0),
  (12600,9974050024,0), (13080,4249956649,1), (15120,5390946499,1),
  (15600,10360761349,0), (17640,807842974,1)]

set_option maxRecDepth 4096 in
private theorem orbit33 : Path 10693908225 (0,807842974,0) points33 := by
  unfold points33
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points34 : List Point := [
  (480,5332417,0), (2520,12530608,1)]

set_option maxRecDepth 4096 in
private theorem orbit34 : Path 20369349 (0,12530608,0) points34 := by
  unfold points34
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

private def points35 : List Point := [
  (6,19,0)]

set_option maxRecDepth 4096 in
private theorem orbit35 : Path 21 (0,19,0) points35 := by
  unfold points35
  repeat' refine Path.cons ?_ ?_
  all_goals first | exact Path.nil _ | decide +kernel

set_option maxRecDepth 4096 in
private theorem row33634985 : (Nat.digits 2 ((2^33634985).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have s0 := emptyWord 194896477400625 33634920
  have s1 := nextDigit false 0 0 0 s0 (zeroRun 194896477400625 33634920)
  have s2 := nextDigit true 36893488147419103022 152060481047297 1 s1 (certified orbit0 0 2 0 33634920 0 1)
  have s3 := nextDigit false 20614 144569533147943 1 s2 (certified orbit1 1 5 0 33634920 0 1)
  have s4 := nextDigit true 36893488147417846382 25372753577508 1 s3 (certified orbit3 7 1 1 33634920 1 3)
  have s5 := nextDigit false 53327945 134976933273626 0 s4 (certified orbit10 0 5 0 33634920 0 51)
  have s6 := nextDigit true 36893488145746822412 20453781150819 0 s5 (certified orbit25 6 5 17 33634920 0 1377)
  have s7 := nextDigit false 40171771629 170151350981112 1 s6 (certified orbit14 0 7 1 33634920 1 153)
  have s8 := nextDigit true 36893487391307918732 31866776355791 1 s7 (certified orbit6 5 9 0 33634920 0 17)
  have s9 := nextDigit false 11310276995380 24674844321542 0 s8 (certified orbit16 9 14 0 33634920 0 221)
  have s10 := nextDigit true 36893352562236203702 85010330741271 1 s9 (certified orbit20 0 3 0 33634920 0 663)
  have s11 := nextDigit false 1307535010540394 177049041027416 0 s10 (certified orbit21 0 3 0 33634920 0 663)
  have s12 := nextDigit true 36883345847553591782 128742445942344 1 s11 (certified orbit27 2 1 2 33634920 1 1989)
  have s13 := nextDigit false 63030812099294895 140612381501928 0 s12 (certified orbit30 4 3 2 33634920 1 1989)
  have s14 := nextDigit true 36582154504257712592 132777446431613 1 s13 (certified orbit5 20 2 1 33634920 0 17)
  have s15 := nextDigit false 1206647803780373359 97609694846525 1 s14 (certified orbit7 4 7 0 33634920 1 17)
  have s16 := nextDigit true 33293508629471496032 20484249960357 1 s15 (certified orbit13 10 9 2 33634920 0 153)
  have s17 := nextDigit false 8037811822645051775 153934707773024 0 s16 (certified orbit15 0 13 1 33634920 0 153)
  have s18 := nextDigit true 24022556902268114432 12388690131750 0 s17 (certified orbit33 6 3 1907 33634920 1 18225)
  have s19 := nextDigit false 13803759753640703999 119894423669999 0 s18 (certified orbit32 0 7 211 33634920 0 10125)
  have s20 := nextDigit true 28140540110657503232 176334908124375 1 s19 (certified orbit34 0 1 13347 33634920 1 9568125)
  have s21 := nextDigit false 2432902008176640000 0 0 s20 (certified orbit35 0 0 5605820 33634920 0 9280784638125)
  have s22 := nextDigit false 0 0 0 s21 (zeroRun 194896477400625 33634920)
  have result := @finish21 33634920 0 0 s22 rfl
  rw [show 33634920+65 = 33634985 by decide] at result
  exact result

set_option maxRecDepth 4096 in
private theorem row64252985 : (Nat.digits 2 ((2^64252985).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have s0 := emptyWord 194896477400625 64252920
  have s1 := nextDigit false 0 0 0 s0 (zeroRun 194896477400625 64252920)
  have s2 := nextDigit true 36893488147419103022 59252634666047 1 s1 (certified orbit0 0 3 0 64252920 1 1)
  have s3 := nextDigit false 20614 51761686766693 1 s2 (certified orbit1 4 9 0 64252920 1 1)
  have s4 := nextDigit true 36893488147417846382 118180599958758 0 s3 (certified orbit4 0 6 0 64252920 1 3)
  have s5 := nextDigit false 53327945 153538502549876 1 s4 (certified orbit8 6 1 2 64252920 0 51)
  have s6 := nextDigit true 36893488145746822412 113261627532069 1 s5 (certified orbit24 7 1 33 64252920 0 1377)
  have s7 := nextDigit false 40171771629 160870566342987 1 s6 (certified orbit11 2 7 3 64252920 1 153)
  have s8 := nextDigit true 36893487391307918732 115393838098916 1 s7 (certified orbit6 7 15 0 64252920 1 17)
  have s9 := nextDigit false 11310276995380 61797982874042 1 s8 (certified orbit16 16 3 1 64252920 1 221)
  have s10 := nextDigit true 36893352562236203702 20044838274396 0 s9 (certified orbit17 1 2 1 64252920 1 663)
  have s11 := nextDigit false 1307535010540394 102802763922416 0 s10 (certified orbit19 0 1 1 64252920 1 663)
  have s12 := nextDigit true 36883345847553591782 119461661304219 0 s11 (certified orbit28 5 2 4 64252920 0 1989)
  have s13 := nextDigit false 63030812099294895 149893166140053 1 s12 (certified orbit29 2 6 3 64252920 0 1989)
  have s14 := nextDigit true 36582154504257712592 142058231069738 1 s13 (certified orbit5 1 11 0 64252920 1 17)
  have s15 := nextDigit false 1206647803780373359 153294402675275 0 s14 (certified orbit7 12 18 0 64252920 1 17)
  have s16 := nextDigit true 33293508629471496032 187538373446607 1 s15 (certified orbit13 12 7 4 64252920 0 153)
  have s17 := nextDigit false 8037811822645051775 14722938201149 0 s16 (certified orbit15 12 7 4 64252920 1 153)
  have s18 := nextDigit true 24022556902268114432 123758105789250 1 s17 (certified orbit33 0 7 3642 64252920 1 18225)
  have s19 := nextDigit false 13803759753640703999 119894423669999 0 s18 (certified orbit32 1 7 404 64252920 1 10125)
  have s20 := nextDigit true 28140540110657503232 176334908124375 1 s19 (certified orbit34 0 1 25497 64252920 1 9568125)
  have s21 := nextDigit false 2432902008176640000 0 0 s20 (certified orbit35 0 0 10708820 64252920 0 9280784638125)
  have s22 := nextDigit false 0 0 0 s21 (zeroRun 194896477400625 64252920)
  have result := @finish21 64252920 0 0 s22 rfl
  rw [show 64252920+65 = 64252985 by decide] at result
  exact result

set_option maxRecDepth 4096 in
private theorem row94870985 : (Nat.digits 2 ((2^94870985).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have s0 := emptyWord 194896477400625 94870920
  have s1 := nextDigit false 0 0 0 s0 (zeroRun 194896477400625 94870920)
  have s2 := nextDigit true 36893488147419103022 161341265685422 0 s1 (certified orbit0 0 4 0 94870920 1 1)
  have s3 := nextDigit false 20614 153850317786068 0 s2 (certified orbit1 6 14 0 94870920 0 1)
  have s4 := nextDigit true 36893488147417846382 16091968939383 0 s3 (certified orbit2 2 1 1 94870920 1 3)
  have s5 := nextDigit false 53327945 172100071826126 0 s4 (certified orbit9 0 7 1 94870920 1 51)
  have s6 := nextDigit true 36893488145746822412 11172996512694 1 s5 (certified orbit23 4 2 48 94870920 1 1377)
  have s7 := nextDigit false 40171771629 151589781704862 0 s6 (certified orbit12 0 2 5 94870920 0 153)
  have s8 := nextDigit true 36893487391307918732 4024422441416 0 s7 (certified orbit6 8 1 1 94870920 0 17)
  have s9 := nextDigit false 11310276995380 98921121426542 0 s8 (certified orbit16 0 13 0 94870920 0 221)
  have s10 := nextDigit true 36893352562236203702 149975823208146 1 s9 (certified orbit18 3 2 2 94870920 1 663)
  have s11 := nextDigit false 1307535010540394 28556486817416 0 s10 (certified orbit22 0 4 1 94870920 1 663)
  have s12 := nextDigit true 36883345847553591782 110180876666094 0 s11 (certified orbit26 7 1 6 94870920 0 1989)
  have s13 := nextDigit false 63030812099294895 159173950778178 1 s12 (certified orbit31 5 1 6 94870920 1 1989)
  have s14 := nextDigit true 36582154504257712592 151339015707863 0 s13 (certified orbit5 5 19 0 94870920 0 17)
  have s15 := nextDigit false 1206647803780373359 14082633103400 1 s14 (certified orbit7 17 11 1 94870920 1 17)
  have s16 := nextDigit true 33293508629471496032 159696019532232 0 s15 (certified orbit13 0 5 5 94870920 1 153)
  have s17 := nextDigit false 8037811822645051775 70407646029899 1 s16 (certified orbit15 10 1 6 94870920 0 153)
  have s18 := nextDigit true 24022556902268114432 40231044046125 0 s17 (certified orbit33 8 11 5378 94870920 0 18225)
  have s19 := nextDigit false 13803759753640703999 119894423669999 0 s18 (certified orbit32 2 7 597 94870920 0 10125)
  have s20 := nextDigit true 28140540110657503232 176334908124375 1 s19 (certified orbit34 0 1 37647 94870920 1 9568125)
  have s21 := nextDigit false 2432902008176640000 0 0 s20 (certified orbit35 0 0 15811820 94870920 0 9280784638125)
  have s22 := nextDigit false 0 0 0 s21 (zeroRun 194896477400625 94870920)
  have result := @finish21 94870920 0 0 s22 rfl
  rw [show 94870920+65 = 94870985 by decide] at result
  exact result

set_option maxRecDepth 4096 in
private theorem row125488985 : (Nat.digits 2 ((2^125488985).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have s0 := emptyWord 194896477400625 125488920
  have s1 := nextDigit false 0 0 0 s0 (zeroRun 194896477400625 125488920)
  have s2 := nextDigit true 36893488147419103022 68533419304172 1 s1 (certified orbit0 0 5 0 125488920 1 1)
  have s3 := nextDigit false 20614 61042471404818 0 s2 (certified orbit1 8 18 0 125488920 1 1)
  have s4 := nextDigit true 36893488147417846382 108899815320633 1 s3 (certified orbit3 4 6 1 125488920 0 3)
  have s5 := nextDigit false 53327945 190661641102376 1 s4 (certified orbit10 1 4 2 125488920 0 51)
  have s6 := nextDigit true 36893488145746822412 103980842893944 1 s5 (certified orbit25 7 1 64 125488920 1 1377)
  have s7 := nextDigit false 40171771629 142308997066737 0 s6 (certified orbit14 5 6 7 125488920 1 153)
  have s8 := nextDigit true 36893487391307918732 87551484184541 1 s7 (certified orbit6 10 6 1 125488920 1 17)
  have s9 := nextDigit false 11310276995380 136044259979042 1 s8 (certified orbit16 6 2 1 125488920 0 221)
  have s10 := nextDigit true 36893352562236203702 85010330741271 1 s9 (certified orbit20 1 3 2 125488920 0 663)
  have s11 := nextDigit false 1307535010540394 149206687113041 0 s10 (certified orbit21 0 2 2 125488920 1 663)
  have s12 := nextDigit true 36883345847553591782 100900092027969 1 s11 (certified orbit27 3 4 7 125488920 1 1989)
  have s13 := nextDigit false 63030812099294895 168454735416303 0 s12 (certified orbit30 5 6 7 125488920 0 1989)
  have s14 := nextDigit true 36582154504257712592 160619800345988 0 s13 (certified orbit5 10 4 1 125488920 0 17)
  have s15 := nextDigit false 1206647803780373359 69767340932150 0 s14 (certified orbit7 6 3 1 125488920 0 17)
  have s16 := nextDigit true 33293508629471496032 131853665617857 1 s15 (certified orbit13 2 3 7 125488920 0 153)
  have s17 := nextDigit false 8037811822645051775 126092353858649 0 s16 (certified orbit15 8 9 7 125488920 1 153)
  have s18 := nextDigit true 24022556902268114432 151600459703625 1 s17 (certified orbit33 2 1 7114 125488920 1 18225)
  have s19 := nextDigit false 13803759753640703999 119894423669999 0 s18 (certified orbit32 3 7 790 125488920 1 10125)
  have s20 := nextDigit true 28140540110657503232 176334908124375 1 s19 (certified orbit34 0 1 49797 125488920 1 9568125)
  have s21 := nextDigit false 2432902008176640000 0 0 s20 (certified orbit35 0 0 20914820 125488920 0 9280784638125)
  have s22 := nextDigit false 0 0 0 s21 (zeroRun 194896477400625 125488920)
  have result := @finish21 125488920 0 0 s22 rfl
  rw [show 125488920+65 = 125488985 by decide] at result
  exact result

set_option maxRecDepth 4096 in
private theorem row156106985 : (Nat.digits 2 ((2^156106985).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have s0 := emptyWord 194896477400625 156106920
  have s1 := nextDigit false 0 0 0 s0 (zeroRun 194896477400625 156106920)
  have s2 := nextDigit true 36893488147419103022 170622050323547 0 s1 (certified orbit0 0 7 0 156106920 1 1)
  have s3 := nextDigit false 20614 163131102424193 1 s2 (certified orbit1 12 23 0 156106920 1 1)
  have s4 := nextDigit true 36893488147417846382 6811184301258 1 s3 (certified orbit4 7 3 2 156106920 0 3)
  have s5 := nextDigit false 53327945 14326732978001 1 s4 (certified orbit8 0 7 2 156106920 1 51)
  have s6 := nextDigit true 36893488145746822412 1892211874569 1 s5 (certified orbit24 0 4 78 156106920 1 1377)
  have s7 := nextDigit false 40171771629 133028212428612 0 s6 (certified orbit11 0 6 8 156106920 1 153)
  have s8 := nextDigit true 36893487391307918732 171078545927666 1 s7 (certified orbit6 13 12 1 156106920 0 17)
  have s9 := nextDigit false 11310276995380 173167398531542 1 s8 (certified orbit16 12 11 1 156106920 1 221)
  have s10 := nextDigit true 36893352562236203702 20044838274396 0 s9 (certified orbit17 3 2 3 156106920 0 663)
  have s11 := nextDigit false 1307535010540394 74960410008041 0 s10 (certified orbit19 0 4 2 156106920 0 663)
  have s12 := nextDigit true 36883345847553591782 91619307389844 0 s11 (certified orbit28 6 4 9 156106920 0 1989)
  have s13 := nextDigit false 63030812099294895 177735520054428 0 s12 (certified orbit29 5 3 9 156106920 1 1989)
  have s14 := nextDigit true 36582154504257712592 169900584984113 0 s13 (certified orbit5 16 15 1 156106920 1 17)
  have s15 := nextDigit false 1206647803780373359 125452048760900 0 s14 (certified orbit7 15 14 1 156106920 1 17)
  have s16 := nextDigit true 33293508629471496032 104011311703482 1 s15 (certified orbit13 4 1 9 156106920 1 153)
  have s17 := nextDigit false 8037811822645051775 181777061687399 0 s16 (certified orbit15 6 3 9 156106920 0 153)
  have s18 := nextDigit true 24022556902268114432 68073397960500 0 s17 (certified orbit33 10 5 8850 156106920 0 18225)
  have s19 := nextDigit false 13803759753640703999 119894423669999 0 s18 (certified orbit32 4 7 983 156106920 1 10125)
  have s20 := nextDigit true 28140540110657503232 176334908124375 1 s19 (certified orbit34 0 1 61947 156106920 1 9568125)
  have s21 := nextDigit false 2432902008176640000 0 0 s20 (certified orbit35 0 0 26017820 156106920 0 9280784638125)
  have s22 := nextDigit false 0 0 0 s21 (zeroRun 194896477400625 156106920)
  have result := @finish21 156106920 0 0 s22 rfl
  rw [show 156106920+65 = 156106985 by decide] at result
  exact result

set_option maxRecDepth 4096 in
private theorem row186724985 : (Nat.digits 2 ((2^186724985).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have s0 := emptyWord 194896477400625 186724920
  have s1 := nextDigit false 0 0 0 s0 (zeroRun 194896477400625 186724920)
  have s2 := nextDigit true 36893488147419103022 77814203942297 0 s1 (certified orbit0 0 8 0 186724920 1 1)
  have s3 := nextDigit false 20614 70323256042943 1 s2 (certified orbit1 13 3 1 186724920 1 1)
  have s4 := nextDigit true 36893488147417846382 99619030682508 0 s3 (certified orbit2 6 4 2 186724920 0 3)
  have s5 := nextDigit false 53327945 32888302254251 1 s4 (certified orbit9 2 5 3 186724920 1 51)
  have s6 := nextDigit true 36893488145746822412 94700058255819 1 s5 (certified orbit23 5 6 94 186724920 1 1377)
  have s7 := nextDigit false 40171771629 123747427790487 0 s6 (certified orbit12 5 1 11 186724920 1 153)
  have s8 := nextDigit true 36893487391307918732 59709130270166 0 s7 (certified orbit6 14 18 1 186724920 0 17)
  have s9 := nextDigit false 11310276995380 15394059683417 0 s8 (certified orbit16 18 1 2 186724920 0 221)
  have s10 := nextDigit true 36893352562236203702 149975823208146 1 s9 (certified orbit18 0 2 3 186724920 0 663)
  have s11 := nextDigit false 1307535010540394 714132903041 1 s10 (certified orbit22 0 2 3 186724920 0 663)
  have s12 := nextDigit true 36883345847553591782 82338522751719 0 s11 (certified orbit26 0 4 10 186724920 0 1989)
  have s13 := nextDigit false 63030812099294895 187016304692553 0 s12 (certified orbit31 0 4 10 186724920 0 1989)
  have s14 := nextDigit true 36582154504257712592 179181369622238 0 s13 (certified orbit5 18 23 1 186724920 0 17)
  have s15 := nextDigit false 1206647803780373359 181136756589650 0 s14 (certified orbit7 2 5 1 186724920 1 17)
  have s16 := nextDigit true 33293508629471496032 76168957789107 0 s15 (certified orbit13 6 13 10 186724920 0 153)
  have s17 := nextDigit false 8037811822645051775 42565292115524 0 s16 (certified orbit15 4 11 10 186724920 0 153)
  have s18 := nextDigit true 24022556902268114432 179442813618000 1 s17 (certified orbit33 4 9 10585 186724920 0 18225)
  have s19 := nextDigit false 13803759753640703999 119894423669999 0 s18 (certified orbit32 5 7 1176 186724920 0 10125)
  have s20 := nextDigit true 28140540110657503232 176334908124375 1 s19 (certified orbit34 0 1 74097 186724920 1 9568125)
  have s21 := nextDigit false 2432902008176640000 0 0 s20 (certified orbit35 0 0 31120820 186724920 0 9280784638125)
  have s22 := nextDigit false 0 0 0 s21 (zeroRun 194896477400625 186724920)
  have result := @finish21 186724920 0 0 s22 rfl
  rw [show 186724920+65 = 186724985 by decide] at result
  exact result

set_option maxRecDepth 4096 in
private theorem row217342985 : (Nat.digits 2 ((2^217342985).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have s0 := emptyWord 194896477400625 217342920
  have s1 := nextDigit false 0 0 0 s0 (zeroRun 194896477400625 217342920)
  have s2 := nextDigit true 36893488147419103022 179902834961672 1 s1 (certified orbit0 0 9 0 217342920 1 1)
  have s3 := nextDigit false 20614 172411887062318 0 s2 (certified orbit1 16 7 1 217342920 0 1)
  have s4 := nextDigit true 36893488147417846382 192426877063758 0 s3 (certified orbit3 2 3 2 217342920 0 3)
  have s5 := nextDigit false 53327945 51449871530501 0 s4 (certified orbit10 2 3 4 217342920 0 51)
  have s6 := nextDigit true 36893488145746822412 187507904637069 0 s5 (certified orbit25 0 3 109 217342920 1 1377)
  have s7 := nextDigit false 40171771629 114466643152362 0 s6 (certified orbit14 3 4 12 217342920 0 153)
  have s8 := nextDigit true 36893487391307918732 143236192013291 1 s7 (certified orbit6 16 3 2 217342920 0 17)
  have s9 := nextDigit false 11310276995380 52517198235917 1 s8 (certified orbit16 4 10 1 217342920 1 221)
  have s10 := nextDigit true 36893352562236203702 85010330741271 1 s9 (certified orbit20 2 3 4 217342920 0 663)
  have s11 := nextDigit false 1307535010540394 121364333198666 1 s10 (certified orbit21 0 1 4 217342920 0 663)
  have s12 := nextDigit true 36883345847553591782 73057738113594 1 s11 (certified orbit27 5 6 12 217342920 1 1989)
  have s13 := nextDigit false 63030812099294895 1400611930053 0 s12 (certified orbit30 0 2 12 217342920 0 1989)
  have s14 := nextDigit true 36582154504257712592 188462154260363 0 s13 (certified orbit5 0 8 1 217342920 0 17)
  have s15 := nextDigit false 1206647803780373359 41924987017775 0 s14 (certified orbit7 9 16 1 217342920 1 17)
  have s16 := nextDigit true 33293508629471496032 48326603874732 1 s15 (certified orbit13 8 11 12 217342920 0 153)
  have s17 := nextDigit false 8037811822645051775 98249999944274 1 s16 (certified orbit15 2 5 12 217342920 0 153)
  have s18 := nextDigit true 24022556902268114432 95915751874875 1 s17 (certified orbit33 12 13 12321 217342920 0 18225)
  have s19 := nextDigit false 13803759753640703999 119894423669999 0 s18 (certified orbit32 6 7 1369 217342920 0 10125)
  have s20 := nextDigit true 28140540110657503232 176334908124375 1 s19 (certified orbit34 0 1 86247 217342920 1 9568125)
  have s21 := nextDigit false 2432902008176640000 0 0 s20 (certified orbit35 0 0 36223820 217342920 0 9280784638125)
  have s22 := nextDigit false 0 0 0 s21 (zeroRun 194896477400625 217342920)
  have result := @finish21 217342920 0 0 s22 rfl
  rw [show 217342920+65 = 217342985 by decide] at result
  exact result

set_option maxRecDepth 4096 in
private theorem row339814985 : (Nat.digits 2 ((2^339814985).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have s0 := emptyWord 194896477400625 339814920
  have s1 := nextDigit false 0 0 0 s0 (zeroRun 194896477400625 339814920)
  have s2 := nextDigit true 36893488147419103022 3567926837297 1 s1 (certified orbit0 0 1 1 339814920 1 1)
  have s3 := nextDigit false 20614 190973456338568 0 s2 (certified orbit1 0 2 1 339814920 0 1)
  have s4 := nextDigit true 36893488147417846382 173865307787508 1 s3 (certified orbit4 2 5 3 339814920 0 3)
  have s5 := nextDigit false 53327945 125696148635501 0 s4 (certified orbit8 3 4 6 339814920 1 51)
  have s6 := nextDigit true 36893488145746822412 168946335360819 1 s5 (certified orbit24 2 3 171 339814920 0 1377)
  have s7 := nextDigit false 40171771629 77343504599862 0 s6 (certified orbit11 3 4 19 339814920 1 153)
  have s8 := nextDigit true 36893487391307918732 87551484184541 1 s7 (certified orbit6 4 6 2 339814920 1 17)
  have s9 := nextDigit false 11310276995380 6113275045292 1 s8 (certified orbit16 6 8 2 339814920 1 221)
  have s10 := nextDigit true 36893352562236203702 20044838274396 0 s9 (certified orbit17 0 2 6 339814920 0 663)
  have s11 := nextDigit false 1307535010540394 19275702179291 1 s10 (certified orbit19 0 2 6 339814920 1 663)
  have s12 := nextDigit true 36883345847553591782 35934599561094 0 s11 (certified orbit28 0 1 19 339814920 0 1989)
  have s13 := nextDigit false 63030812099294895 38523750482553 0 s12 (certified orbit29 0 1 19 339814920 0 1989)
  have s14 := nextDigit true 36582154504257712592 30688815412238 1 s13 (certified orbit5 17 21 2 339814920 0 17)
  have s15 := nextDigit false 1206647803780373359 69767340932150 0 s14 (certified orbit7 0 3 2 339814920 0 17)
  have s16 := nextDigit true 33293508629471496032 131853665617857 1 s15 (certified orbit13 2 3 19 339814920 0 153)
  have s17 := nextDigit false 8037811822645051775 126092353858649 0 s16 (certified orbit15 8 9 19 339814920 1 153)
  have s18 := nextDigit true 24022556902268114432 151600459703625 1 s17 (certified orbit33 2 1 19264 339814920 1 18225)
  have s19 := nextDigit false 13803759753640703999 119894423669999 0 s18 (certified orbit32 3 7 2140 339814920 1 10125)
  have s20 := nextDigit true 28140540110657503232 176334908124375 1 s19 (certified orbit34 0 1 134847 339814920 1 9568125)
  have s21 := nextDigit false 2432902008176640000 0 0 s20 (certified orbit35 0 0 56635820 339814920 0 9280784638125)
  have s22 := nextDigit false 0 0 0 s21 (zeroRun 194896477400625 339814920)
  have result := @finish21 339814920 0 0 s22 rfl
  rw [show 339814920+65 = 339814985 by decide] at result
  exact result

set_option maxRecDepth 4096 in
private theorem row462286985 : (Nat.digits 2 ((2^462286985).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have s0 := emptyWord 194896477400625 462286920
  have s1 := nextDigit false 0 0 0 s0 (zeroRun 194896477400625 462286920)
  have s2 := nextDigit true 36893488147419103022 22129496113547 0 s1 (certified orbit0 0 6 1 462286920 0 1)
  have s3 := nextDigit false 20614 14638548214193 1 s2 (certified orbit1 10 21 1 462286920 0 1)
  have s4 := nextDigit true 36893488147417846382 155303738511258 0 s3 (certified orbit2 0 3 4 462286920 0 3)
  have s5 := nextDigit false 53327945 5045948339876 1 s4 (certified orbit9 4 3 9 462286920 0 51)
  have s6 := nextDigit true 36893488145746822412 150384766084569 0 s5 (certified orbit23 0 7 232 462286920 1 1377)
  have s7 := nextDigit false 40171771629 40220366047362 1 s6 (certified orbit12 7 6 26 462286920 1 153)
  have s8 := nextDigit true 36893487391307918732 31866776355791 1 s7 (certified orbit6 11 9 3 462286920 1 17)
  have s9 := nextDigit false 11310276995380 154605829255292 0 s8 (certified orbit16 9 7 3 462286920 1 221)
  have s10 := nextDigit true 36893352562236203702 149975823208146 1 s9 (certified orbit18 4 2 9 462286920 1 663)
  have s11 := nextDigit false 1307535010540394 112083548560541 1 s10 (certified orbit22 0 3 8 462286920 1 663)
  have s12 := nextDigit true 36883345847553591782 193707938409219 1 s11 (certified orbit26 3 2 26 462286920 0 1989)
  have s13 := nextDigit false 63030812099294895 75646889035053 0 s12 (certified orbit31 7 6 26 462286920 1 1989)
  have s14 := nextDigit true 36582154504257712592 67811953964738 0 s13 (certified orbit5 13 9 3 462286920 0 17)
  have s15 := nextDigit false 1206647803780373359 97609694846525 1 s14 (certified orbit7 10 7 3 462286920 1 17)
  have s16 := nextDigit true 33293508629471496032 20484249960357 1 s15 (certified orbit13 10 9 26 462286920 0 153)
  have s17 := nextDigit false 8037811822645051775 153934707773024 0 s16 (certified orbit15 0 13 25 462286920 0 153)
  have s18 := nextDigit true 24022556902268114432 12388690131750 0 s17 (certified orbit33 6 3 26207 462286920 1 18225)
  have s19 := nextDigit false 13803759753640703999 119894423669999 0 s18 (certified orbit32 0 7 2911 462286920 0 10125)
  have s20 := nextDigit true 28140540110657503232 176334908124375 1 s19 (certified orbit34 0 1 183447 462286920 1 9568125)
  have s21 := nextDigit false 2432902008176640000 0 0 s20 (certified orbit35 0 0 77047820 462286920 0 9280784638125)
  have s22 := nextDigit false 0 0 0 s21 (zeroRun 194896477400625 462286920)
  have result := @finish21 462286920 0 0 s22 rfl
  rw [show 462286920+65 = 462286985 by decide] at result
  exact result

set_option maxRecDepth 4096 in
private theorem row554140985 : (Nat.digits 2 ((2^554140985).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have s0 := emptyWord 194896477400625 554140920
  have s1 := nextDigit false 0 0 0 s0 (zeroRun 194896477400625 554140920)
  have s2 := nextDigit true 36893488147419103022 133498911771047 1 s1 (certified orbit0 0 10 1 554140920 1 1)
  have s3 := nextDigit false 20614 126007963871693 0 s2 (certified orbit1 17 11 2 554140920 0 1)
  have s4 := nextDigit true 36893488147417846382 43934322853758 1 s3 (certified orbit2 5 7 5 554140920 1 3)
  have s5 := nextDigit false 53327945 60730656168626 0 s4 (certified orbit9 6 1 11 554140920 1 51)
  have s6 := nextDigit true 36893488145746822412 39015350427069 1 s5 (certified orbit23 1 3 279 554140920 1 1377)
  have s7 := nextDigit false 40171771629 12378012132987 1 s6 (certified orbit12 3 4 31 554140920 0 153)
  have s8 := nextDigit true 36893487391307918732 87551484184541 1 s7 (certified orbit6 17 6 4 554140920 1 17)
  have s9 := nextDigit false 11310276995380 71078767512167 1 s8 (certified orbit16 6 17 3 554140920 0 221)
  have s10 := nextDigit true 36893352562236203702 149975823208146 1 s9 (certified orbit18 1 2 10 554140920 1 663)
  have s11 := nextDigit false 1307535010540394 84241194646166 1 s10 (certified orbit22 0 1 10 554140920 1 663)
  have s12 := nextDigit true 36883345847553591782 165865584494844 0 s11 (certified orbit26 5 6 31 554140920 0 1989)
  have s13 := nextDigit false 63030812099294895 103489242949428 0 s12 (certified orbit31 2 3 31 554140920 0 1989)
  have s14 := nextDigit true 36582154504257712592 95654307879113 0 s13 (certified orbit5 3 14 3 554140920 0 17)
  have s15 := nextDigit false 1206647803780373359 69767340932150 0 s14 (certified orbit7 13 3 4 554140920 0 17)
  have s16 := nextDigit true 33293508629471496032 131853665617857 1 s15 (certified orbit13 2 3 31 554140920 0 153)
  have s17 := nextDigit false 8037811822645051775 126092353858649 0 s16 (certified orbit15 8 9 31 554140920 1 153)
  have s18 := nextDigit true 24022556902268114432 151600459703625 1 s17 (certified orbit33 2 1 31414 554140920 1 18225)
  have s19 := nextDigit false 13803759753640703999 119894423669999 0 s18 (certified orbit32 3 7 3490 554140920 1 10125)
  have s20 := nextDigit true 28140540110657503232 176334908124375 1 s19 (certified orbit34 0 1 219897 554140920 1 9568125)
  have s21 := nextDigit false 2432902008176640000 0 0 s20 (certified orbit35 0 0 92356820 554140920 0 9280784638125)
  have s22 := nextDigit false 0 0 0 s21 (zeroRun 194896477400625 554140920)
  have result := @finish21 554140920 0 0 s22 rfl
  rw [show 554140920+65 = 554140985 by decide] at result
  exact result

set_option maxRecDepth 4096 in
private theorem row584758985 : (Nat.digits 2 ((2^584758985).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have s0 := emptyWord 194896477400625 584758920
  have s1 := nextDigit false 0 0 0 s0 (zeroRun 194896477400625 584758920)
  have s2 := nextDigit true 36893488147419103022 40691065389797 1 s1 (certified orbit0 0 11 1 584758920 0 1)
  have s3 := nextDigit false 20614 33200117490443 1 s2 (certified orbit1 19 15 2 584758920 0 1)
  have s4 := nextDigit true 36893488147417846382 136742169235008 0 s3 (certified orbit3 0 5 5 584758920 0 3)
  have s5 := nextDigit false 53327945 79292225444876 1 s4 (certified orbit10 7 6 11 584758920 0 51)
  have s6 := nextDigit true 36893488145746822412 131823196808319 0 s5 (certified orbit25 4 2 295 584758920 0 1377)
  have s7 := nextDigit false 40171771629 3097227494862 0 s6 (certified orbit14 2 1 33 584758920 1 153)
  have s8 := nextDigit true 36893487391307918732 171078545927666 1 s7 (certified orbit6 0 12 3 584758920 1 17)
  have s9 := nextDigit false 11310276995380 108201906064667 1 s8 (certified orbit16 12 5 4 584758920 0 221)
  have s10 := nextDigit true 36893352562236203702 85010330741271 1 s9 (certified orbit20 4 3 11 584758920 0 663)
  have s11 := nextDigit false 1307535010540394 9994917541166 1 s10 (certified orbit21 0 4 10 584758920 1 663)
  have s12 := nextDigit true 36883345847553591782 156584799856719 0 s11 (certified orbit27 0 7 32 584758920 0 1989)
  have s13 := nextDigit false 63030812099294895 112770027587553 0 s12 (certified orbit30 1 7 32 584758920 1 1989)
  have s14 := nextDigit true 36582154504257712592 104935092517238 0 s13 (certified orbit5 6 22 3 584758920 1 17)
  have s15 := nextDigit false 1206647803780373359 125452048760900 0 s14 (certified orbit7 1 14 3 584758920 1 17)
  have s16 := nextDigit true 33293508629471496032 104011311703482 1 s15 (certified orbit13 4 1 33 584758920 1 153)
  have s17 := nextDigit false 8037811822645051775 181777061687399 0 s16 (certified orbit15 6 3 33 584758920 0 153)
  have s18 := nextDigit true 24022556902268114432 68073397960500 0 s17 (certified orbit33 10 5 33150 584758920 0 18225)
  have s19 := nextDigit false 13803759753640703999 119894423669999 0 s18 (certified orbit32 4 7 3683 584758920 1 10125)
  have s20 := nextDigit true 28140540110657503232 176334908124375 1 s19 (certified orbit34 0 1 232047 584758920 1 9568125)
  have s21 := nextDigit false 2432902008176640000 0 0 s20 (certified orbit35 0 0 97459820 584758920 0 9280784638125)
  have s22 := nextDigit false 0 0 0 s21 (zeroRun 194896477400625 584758920)
  have result := @finish21 584758920 0 0 s22 rfl
  rw [show 584758920+65 = 584758985 by decide] at result
  exact result

set_option maxRecDepth 4096 in
private theorem row615376985 : (Nat.digits 2 ((2^615376985).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have s0 := emptyWord 194896477400625 615376920
  have s1 := nextDigit false 0 0 0 s0 (zeroRun 194896477400625 615376920)
  have s2 := nextDigit true 36893488147419103022 142779696409172 0 s1 (certified orbit0 0 12 1 615376920 1 1)
  have s3 := nextDigit false 20614 135288748509818 1 s2 (certified orbit1 22 20 2 615376920 0 1)
  have s4 := nextDigit true 36893488147417846382 34653538215633 1 s3 (certified orbit4 4 1 6 615376920 1 3)
  have s5 := nextDigit false 53327945 97853794721126 0 s4 (certified orbit8 5 2 12 615376920 1 51)
  have s6 := nextDigit true 36893488145746822412 29734565788944 1 s5 (certified orbit24 5 6 310 615376920 0 1377)
  have s7 := nextDigit false 40171771629 188712920257362 1 s6 (certified orbit11 5 1 35 615376920 1 153)
  have s8 := nextDigit true 36893487391307918732 59709130270166 0 s7 (certified orbit6 2 18 3 615376920 1 17)
  have s9 := nextDigit false 11310276995380 145325044617167 0 s8 (certified orbit16 18 15 4 615376920 1 221)
  have s10 := nextDigit true 36893352562236203702 20044838274396 0 s9 (certified orbit17 4 2 12 615376920 1 663)
  have s11 := nextDigit false 1307535010540394 130645117836791 0 s10 (certified orbit19 0 3 11 615376920 1 663)
  have s12 := nextDigit true 36883345847553591782 147304015218594 0 s11 (certified orbit28 3 7 34 615376920 0 1989)
  have s13 := nextDigit false 63030812099294895 122050812225678 0 s12 (certified orbit29 7 4 35 615376920 0 1989)
  have s14 := nextDigit true 36582154504257712592 114215877155363 1 s13 (certified orbit5 12 7 4 615376920 1 17)
  have s15 := nextDigit false 1206647803780373359 181136756589650 0 s14 (certified orbit7 8 5 4 615376920 1 17)
  have s16 := nextDigit true 33293508629471496032 76168957789107 0 s15 (certified orbit13 6 13 34 615376920 0 153)
  have s17 := nextDigit false 8037811822645051775 42565292115524 0 s16 (certified orbit15 4 11 34 615376920 0 153)
  have s18 := nextDigit true 24022556902268114432 179442813618000 1 s17 (certified orbit33 4 9 34885 615376920 0 18225)
  have s19 := nextDigit false 13803759753640703999 119894423669999 0 s18 (certified orbit32 5 7 3876 615376920 0 10125)
  have s20 := nextDigit true 28140540110657503232 176334908124375 1 s19 (certified orbit34 0 1 244197 615376920 1 9568125)
  have s21 := nextDigit false 2432902008176640000 0 0 s20 (certified orbit35 0 0 102562820 615376920 0 9280784638125)
  have s22 := nextDigit false 0 0 0 s21 (zeroRun 194896477400625 615376920)
  have result := @finish21 615376920 0 0 s22 rfl
  rw [show 615376920+65 = 615376985 by decide] at result
  exact result

end PascalDozen
open PascalDozen

open private OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.haveWitness from OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro t ht h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.haveWitness t 1 33634985 ht h rfl row33634985 (by decide)
  · exact OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.haveWitness t 2 64252985 ht h rfl row64252985 (by decide)
  · exact OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.haveWitness t 3 94870985 ht h rfl row94870985 (by decide)
  · exact OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.haveWitness t 4 125488985 ht h rfl row125488985 (by decide)
  · exact OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.haveWitness t 5 156106985 ht h rfl row156106985 (by decide)
  · exact OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.haveWitness t 6 186724985 ht h rfl row186724985 (by decide)
  · exact OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.haveWitness t 7 217342985 ht h rfl row217342985 (by decide)
  · exact OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.haveWitness t 11 339814985 ht h rfl row339814985 (by decide)
  · exact OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.haveWitness t 15 462286985 ht h rfl row462286985 (by decide)
  · exact OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.haveWitness t 18 554140985 ht h rfl row554140985 (by decide)
  · exact OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.haveWitness t 19 584758985 ht h rfl row584758985 (by decide)
  · exact OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.haveWitness t 20 615376985 ht h rfl row615376985 (by decide)
