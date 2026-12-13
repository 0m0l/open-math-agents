import OMAReductions.R_oeis_a233386_R1

-- Credit: @i-qedaudit

/-
Sun's conjecture in OEIS A233386 asks for k positive parts summing to n,
with two distinct values and a kth power as the product of their totients.
The following two ranges are proved without hypotheses.

* For all k ≥ 3, every n from 3k through 100k works. For each of seven
  totient values T, tables of triples give an interval of
  starting sums with totient product T³. Appending a or b with
  φ(a) = φ(b) = T extends the interval to the next arity. The two translated
  intervals overlap. The resulting seven ranges cover the entire strip.

* For k ≥ 700, every positive multiple of every m with
  6k < m ≤ 2^(floor(k/3)) works. A block of 40 even powers of two adds to
  354 and realizes every totient product 2^e for 13 ≤ e ≤ 82. Repeating
  these blocks makes the exponent adjustable modulo k. Powers of two fill
  the remaining places and sum. Scaling all parts by d contributes a
  factor φ(d)^k and a computable power of two, which the blocks also absorb.

A large prime factor can be removed by strong induction. In a positive
k-part representation of m, each part is at most m-k+1. Consequently a
prime p with m+1 < p+k is coprime to every part, and scaling by p multiplies
their totient product by φ(p)^k. Cofactors between k and 2k (strictly) are
handled by ones and twos. Thus one remaining question concerns large primes
with very small cofactors, and the other concerns integers whose prime
factors p, with complementary cofactor m, satisfy p+k ≤ m+1.

https://oeis.org/A233386
-/

namespace OMA.R_oeis_a233386_R1_H2_R1

lemma succ_le_two_exp (u : ℕ) : u+1 ≤ 2^u := by
  induction u with
  | zero => decide
  | succ u hu => rw [pow_succ]; omega

lemma binary_parts (s n : ℕ) (h1 : s ≤ n) (h2 : n < 2^s) :
    ∃ l : List ℕ, l.length=s ∧ l.sum=n ∧ ∀ v ∈ l, ∃ e : ℕ, v=2^e := by
  induction s generalizing n with
  | zero =>
    have : n=0 := by simpa using h2
    exact ⟨[],rfl,by simp [this],by simp⟩
  | succ s ih =>
    have add (a : ℕ) (hlo : 2^a+s ≤ n) (hhi : n-2^a < 2^s) :
        ∃ l : List ℕ, l.length=s+1 ∧ l.sum=n ∧ ∀ v ∈ l, ∃ e : ℕ, v=2^e := by
      obtain ⟨l,hl,hs,mem⟩ := ih (n-2^a) (by omega) hhi
      refine ⟨2^a::l,by simp [hl],by simp [hs]; omega,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl|h
      · exact ⟨a,rfl⟩
      · exact mem v h
    cases s with
    | zero =>
      have eq : n=1 := by norm_num at h2; omega
      exact ⟨[1],rfl,by simp [eq],by simpa using (show ∃ e : ℕ, 1=2^e from ⟨0,rfl⟩)⟩
    | succ u =>
      have low := succ_le_two_exp u
      have p : 2^(u+1)=2^u*2 := pow_succ _ _
      have q : 2^(u+1+1)=2^(u+1)*2 := pow_succ _ _
      by_cases small : n ≤ 2^(u+1)
      · exact add 0 (by simp; omega) (by simp; omega)
      by_cases big : 2^(u+1)+(u+1) ≤ n
      · exact add (u+1) big (by omega)
      · exact add u (by omega) (by omega)

lemma totient_of_binary {l : List ℕ} (h : ∀ v ∈ l, ∃ e : ℕ, v=2^e) :
    (∀ v ∈ l, 0 < v) ∧ ∃ z : ℕ, (l.map Nat.totient).prod=2^z := by
  induction l with
  | nil => exact ⟨by simp,0,rfl⟩
  | cons a l ih =>
    obtain ⟨e,rfl⟩ := h a (by simp)
    obtain ⟨pos,z,hz⟩ := ih (fun v hv => h v (by simp [hv]))
    refine ⟨?_,e-1+z,?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|hh
      · positivity
      · exact pos _ hh
    · have val : (2^e).totient=2^(e-1) := by
        cases e with
        | zero => simp
        | succ e => simp [Nat.totient_prime_pow_succ Nat.prime_two]
      simp [hz,val,pow_add]

lemma phi_scaled_power (d e : ℕ) : (d*2^(e+1)).totient = (2*d).totient*2^e := by
  induction e with
  | zero => simp [Nat.mul_comm]
  | succ e ih =>
    have even : Even (d*2^(e+1)) := ⟨d*2^e,by rw [pow_succ]; ring⟩
    have eq : d*2^(e+1+1)=2*(d*2^(e+1)) := by rw [pow_succ 2 (e+1)]; ring
    rw [eq,Nat.totient_two_mul_of_even even,ih,pow_succ]
    ring

lemma phi_scale_ratio (d : ℕ) : ∃ δ : ℕ, (2*d).totient=d.totient*2^δ := by
  rcases Nat.even_or_odd d with he | ho
  · exact ⟨1,by rw [Nat.totient_two_mul_of_even he,pow_one,Nat.mul_comm]⟩
  · exact ⟨0,by simp [Nat.totient_two_mul_of_odd ho]⟩

lemma scaled_binary_list (d : ℕ) (l : List ℕ) (h : ∀ v ∈ l, ∃ e : ℕ, v=2^e) :
    ∃ z : ℕ, (l.map (fun v => (d*v).totient)).prod=d.totient^l.length*2^z := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨e,rfl⟩ := h a (by simp)
    obtain ⟨b,hb⟩ := ih (fun v hv => h v (by simp [hv]))
    obtain ⟨u,hu⟩ : ∃ u : ℕ, (d*2^e).totient=d.totient*2^u := by
      cases e with
      | zero => exact ⟨0,by simp⟩
      | succ e =>
        obtain ⟨δ,hd⟩ := phi_scale_ratio d
        exact ⟨δ+e,by rw [phi_scaled_power,hd,pow_add]; ring⟩
    exact ⟨u+b,by simp [hu,hb,pow_succ,pow_add]; ring⟩

lemma scaled_block_product (d : ℕ) (l : List ℕ) :
    (l.map (fun e => (d*2^(e+1)).totient)).prod=(2*d).totient^l.length*2^l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change (d*2^(a+1)).totient*(l.map (fun e => (d*2^(e+1)).totient)).prod =
      (2*d).totient^(l.length+1)*2^(a+l.sum)
    rw [phi_scaled_power,ih,pow_succ,pow_add]
    ring

lemma balanced_exponent (base k : ℕ) (hk : 0 < k) :
    ∃ j u : ℕ, j < k ∧ base+j=k*u := by
  have h := Nat.mod_add_div base k
  have lt := Nat.mod_lt base hk
  by_cases zero : base%k=0
  · exact ⟨0,base/k,hk,by omega⟩
  · exact ⟨k-base%k,base/k+1,by omega,by rw [Nat.mul_succ]; omega⟩

lemma index_parts {k n t : ℕ} (l : List ℕ) (len : l.length=k) (sum : l.sum=n)
    (pos : ∀ v ∈ l, 0 < v) {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b)
    (prod : (l.map Nat.totient).prod=t^k) :
    ∃ x : Fin k → ℕ, (∀ i,0 < x i) ∧ ∑ i,x i=n ∧
      (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i,(x i).totient=t^k := by
  subst k
  refine ⟨fun i => l[i.val],fun i => pos _ (List.getElem_mem _),?_,?_,t,?_⟩
  · simpa only [Fin.sum_univ_getElem] using sum
  · obtain ⟨i,hi,eqi⟩ := List.getElem_of_mem ha
    obtain ⟨j,hj,eqj⟩ := List.getElem_of_mem hb
    exact ⟨⟨i,hi⟩,⟨j,hj⟩,by simpa [eqi,eqj] using ne⟩
  · rw [←Fin.prod_ofFn,List.ofFn_getElem_eq_map]
    exact prod

/- For each of the seventy attainable exponents the row gives the numbers
of parts equal to 2, 4, 8 and so on. Every row uses both 2 and 4. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma one_block (j : ℕ) (hj : j ≤ 69) :
    ∃ l : List ℕ, l.length=40 ∧ (l.map (fun e => 2^(e+1))).sum=354 ∧
      l.sum=13+j ∧ 0 ∈ l ∧ 1 ∈ l := by
  let rows : List (List ℕ) := [
    [35,3,0,1,0,0,0,1],[35,1,3,0,0,0,0,1],[33,4,2,0,0,0,0,1],[31,7,1,0,0,0,0,1],[29,10,0,0,0,0,0,1],[35,1,1,1,0,0,2],[33,4,0,1,0,0,2],
    [33,2,3,0,0,0,2],[31,5,2,0,0,0,2],[29,8,1,0,0,0,2],[33,2,1,1,0,2,1],[31,5,0,1,0,2,1],[31,3,3,0,0,2,1],[29,6,2,0,0,2,1],
    [31,3,1,1,2,1,1],[31,3,1,1,0,4],[31,1,4,0,0,4],[31,1,2,1,4,0,1],[31,1,2,1,2,3],[31,1,0,4,1,3],[31,1,0,2,4,2],
    [31,1,0,0,7,1],[29,2,2,1,4,2],[29,2,0,4,3,2],[29,2,0,2,6,1],[29,2,0,0,9],[27,3,2,1,6,1],[27,3,0,4,5,1],
    [27,3,0,2,8],[27,1,3,1,8],[27,1,1,4,7],[25,4,0,4,7],[25,2,3,3,7],[25,2,1,6,6],[23,5,0,6,6],
    [23,3,3,5,6],[23,3,1,8,5],[23,1,4,7,5],[23,1,2,10,4],[23,1,0,13,3],[21,2,4,9,4],[21,2,2,12,3],
    [21,2,0,15,2],[19,3,4,11,3],[19,3,2,14,2],[19,3,0,17,1],[19,1,3,16,1],[19,1,1,19],[17,4,0,19],
    [17,2,3,18],[15,5,2,18],[15,3,5,17],[15,1,8,16],[13,4,7,16],[13,2,10,15],[11,5,9,15],
    [11,3,12,14],[11,1,15,13],[9,4,14,13],[9,2,17,12],[7,5,16,12],[7,3,19,11],[7,1,22,10],
    [5,4,21,10],[5,2,24,9],[3,5,23,9],[3,3,26,8],[3,1,29,7],[1,4,28,7],[1,2,31,6]]
  let unpack (c : List ℕ) := c.zipIdx.flatMap (fun a => List.replicate a.1 a.2)
  have verified : ∀ i : Fin 70, let l := unpack (rows.getD i.val [])
    l.length=40 ∧ (l.map (fun e => 2^(e+1))).sum=354 ∧ l.sum=13+i.val ∧ 0 ∈ l ∧ 1 ∈ l := by
    decide +kernel
  exact ⟨_,verified ⟨j,by omega⟩⟩

lemma blocks (t j : ℕ) (hj : j ≤ 69*t) :
    ∃ l : List ℕ, l.length=40*t ∧ (l.map (fun e => 2^(e+1))).sum=354*t ∧
      l.sum=13*t+j ∧ (0 < t → 0 ∈ l ∧ 1 ∈ l) := by
  induction t generalizing j with
  | zero =>
    have e : j=0 := by omega
    exact ⟨[],by simp,by simp,by simp [e],by simp⟩
  | succ t ih =>
    let b := min j 69
    have small : b ≤ 69 := Nat.min_le_right _ _
    have rest : j-b ≤ 69*t := by dsimp [b]; omega
    obtain ⟨x,lx,sx,ex,zx,ox⟩ := one_block b small
    obtain ⟨y,ly,sy,ey,_⟩ := ih (j-b) rest
    refine ⟨x++y,?_,?_,?_,?_⟩
    · simp [lx,ly,Nat.mul_succ,Nat.add_comm]
    · simp [sx,sy,Nat.mul_succ,Nat.add_comm]
    · simp only [List.sum_append,ex,ey,Nat.mul_succ]
      dsimp [b]
      omega
    · intro _
      exact ⟨List.mem_append_left _ zx,List.mem_append_left _ ox⟩

lemma scaled_sum (d : ℕ) (l : List ℕ) : (l.map (fun x => d*x)).sum=d*l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,Nat.mul_add]

lemma binary_dilates {k m d b : ℕ} (hk : 0 < k) (hd : 0 < d) (ht : 0 < b)
    (slots : 40*b ≤ k) (paid : 354*b ≤ m)
    (room : k-40*b ≤ m-354*b) (reach : m-354*b < 2^(k-40*b))
    (enough : k-1 ≤ 69*b) :
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = d*m ∧
      (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, (x i).totient = t^k := by
  obtain ⟨f,hfl,hfs,fp⟩ := binary_parts (k-40*b) (m-354*b) room reach
  obtain ⟨z,hz⟩ := scaled_binary_list d f fp
  obtain ⟨δ,hδ⟩ := phi_scale_ratio d
  obtain ⟨j,u,hj,he⟩ := balanced_exponent (δ*(40*b)+13*b+z) k hk
  obtain ⟨l,hll,hls,hle,distinct⟩ := blocks b j (by omega)
  obtain ⟨h0,h1⟩ := distinct ht
  let base := (l.map (fun e => 2^(e+1))) ++ f
  have blen : base.length=k := by simp [base,hll,hfl]; omega
  have bsum : base.sum=m := by simp [base,hls,hfs]; omega
  have binary : ∀ v ∈ base, ∃ e : ℕ, v=2^e := by
    intro v hv
    rcases List.mem_append.mp hv with fromBlock|fromFiller
    · obtain ⟨e,_,rfl⟩ := List.mem_map.mp fromBlock
      exact ⟨e+1,rfl⟩
    · exact fp _ fromFiller
  have bpos : ∀ v ∈ base, 0 < v := (totient_of_binary binary).1
  have two : 2 ∈ base := List.mem_append_left _ (List.mem_map.mpr ⟨0,h0,rfl⟩)
  have four : 4 ∈ base := List.mem_append_left _ (List.mem_map.mpr ⟨1,h1,rfl⟩)
  have pbl : (base.map (fun v => (d*v).totient)).prod=(d.totient*2^u)^k := by
    have eq : δ*(40*b)+(13*b+j)+z = u*k := by rw [Nat.mul_comm u k]; omega
    change (((l.map (fun e => 2^(e+1)))++f).map (fun v => (d*v).totient)).prod=_
    simp only [List.map_append,List.prod_append,List.map_map,Function.comp_def]
    rw [scaled_block_product,hll,hle,hz,hfl,hδ,mul_pow,←pow_mul]
    calc
      _ = (d.totient^(40*b)*d.totient^(k-40*b)) *
            ((2^(δ*(40*b))*2^(13*b+j))*2^z) := by ring
      _ = _ := by
        rw [←pow_add d.totient,←pow_add (2:ℕ),←pow_add (2:ℕ),eq,
            show 40*b+(k-40*b)=k by omega,pow_mul,mul_pow]
  apply index_parts (base.map (fun v => d*v)) (by simpa using blen)
    (by rw [scaled_sum,bsum]) (a:=d*2) (b:=d*4)
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact Nat.mul_pos hd (bpos _ hw)
  · exact List.mem_map.mpr ⟨2,two,rfl⟩
  · exact List.mem_map.mpr ⟨4,four,rfl⟩
  · omega
  · simpa only [List.map_map,Function.comp_def] using pbl

/-- For every k at least 700, every multiple of every integer in this
exponentially growing interval satisfies the full kth-power conclusion. -/
lemma exponential_dilates {k m d : ℕ} (hk : 700 ≤ k) (lo : 6*k < m)
    (hi : m ≤ 2^(k/3)) (hd : 0 < d) :
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = d*m ∧
      (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, (x i).totient = t^k := by
  let b := (k+67)/69
  have ht : 0 < b := by dsimp [b]; omega
  have slots : 40*b ≤ k := by dsimp [b]; omega
  have paid : 354*b ≤ m := by dsimp [b]; omega
  have room : k-40*b ≤ m-354*b := by dsimp [b]; omega
  have ex : k/3 ≤ k-40*b := by dsimp [b]; omega
  have enough : k-1 ≤ 69*b := by dsimp [b]; omega
  apply binary_dilates (by omega) hd ht slots paid room _ enough
  have p : 2^(k/3) ≤ 2^(k-40*b) := Nat.pow_le_pow_right (by decide) ex
  omega

lemma triple_seed (T L : ℕ) (rows : List (ℕ × ℕ × ℕ))
    (checked : ∀ i : Fin rows.length, let (a,b,c) := rows.get i
      0 < a ∧ 0 < b ∧ a < c ∧ a+b+c=L+i.val ∧ a.totient*b.totient*c.totient=T^3)
    (n : ℕ) (lo : L ≤ n) (hi : n < L+rows.length) :
    ∃ l : List ℕ, l.length=3 ∧ l.sum=n ∧ (∀ v ∈ l, 0 < v) ∧
    (∃ a ∈ l, ∃ b ∈ l, a ≠ b) ∧ (l.map Nat.totient).prod=T^(3) := by
  let i : Fin rows.length := ⟨n-L,by omega⟩
  have h := checked i
  rcases eq : rows.get i with ⟨a,b,c⟩
  rw [eq] at h
  obtain ⟨pa,pb,ac,sum,prod⟩ := h
  change a+b+c=L+(n-L) at sum
  refine ⟨[a,b,c],rfl,by simp; omega,?_,⟨a,by simp,c,by simp,by omega⟩,?_⟩
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl <;> omega
  · simpa [Nat.mul_assoc] using prod

lemma propagate_band {a b L U T : ℕ} (ap : 0 < a) (ab : a ≤ b)
    (fa : a.totient=T) (fb : b.totient=T) (width : L+b ≤ U+a+1)
    (seed : ∀ n, L ≤ n → n ≤ U → ∃ l : List ℕ, l.length=3 ∧ l.sum=n ∧ (∀ v ∈ l, 0 < v) ∧
    (∃ a ∈ l, ∃ b ∈ l, a ≠ b) ∧ (l.map Nat.totient).prod=T^(3))
    (r n : ℕ) (lo : L+a*r ≤ n) (hi : n ≤ U+b*r) :
    ∃ l : List ℕ, l.length=(3+r) ∧ l.sum=n ∧ (∀ v ∈ l, 0 < v) ∧
    (∃ a ∈ l, ∃ b ∈ l, a ≠ b) ∧ (l.map Nat.totient).prod=T^((3+r)) := by
  induction r generalizing n with
  | zero => exact seed n (by simpa using lo) (by simpa using hi)
  | succ r ih =>
    rw [Nat.mul_succ] at lo hi
    have add (v : ℕ) (pos : 0 < v) (phi : v.totient=T)
        (vle : v ≤ n) (above : L+a*r ≤ n-v) (below : n-v ≤ U+b*r) :
        ∃ l : List ℕ, l.length=(3+(r+1)) ∧ l.sum=n ∧ (∀ v ∈ l, 0 < v) ∧
    (∃ a ∈ l, ∃ b ∈ l, a ≠ b) ∧ (l.map Nat.totient).prod=T^((3+(r+1))) := by
      obtain ⟨l,hl,hs,hp,⟨x,hx,y,hy,ne⟩,he⟩ := ih (n-v) above below
      refine ⟨v::l,by simp [hl]; omega,by simp [hs]; omega,?_,
        ⟨x,List.mem_cons_of_mem _ hx,y,List.mem_cons_of_mem _ hy,ne⟩,?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl|h
        · exact pos
        · exact hp t h
      · change v.totient*(l.map Nat.totient).prod=T^(3+r+1)
        rw [phi,he,pow_succ,Nat.mul_comm]
    by_cases small : n ≤ U+b*r+a
    · exact add a ap fa (by omega) (by omega) (by omega)
    · have lr := Nat.mul_le_mul_right r ab
      exact add b (ap.trans_le ab) fb (by omega) (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma band32 (r n : ℕ) (lo : 300+51*r ≤ n) (hi : n ≤ 356+102*r) :
    ∃ l : List ℕ, l.length=3+r ∧ l.sum=n ∧ (∀ v ∈ l, 0 < v) ∧
      (∃ x ∈ l, ∃ y ∈ l, x ≠ y) ∧ (l.map Nat.totient).prod=32^(3+r) := by
  let rows : List (ℕ × ℕ × ℕ) := [
    (32,64,204),(17,80,204),(30,136,136),(15,128,160),(15,32,257),(16,32,257),(15,34,257),(16,34,257),
    (17,51,240),(20,32,257),(48,102,160),(15,136,160),(15,40,257),(5,51,257),(16,128,170),(24,34,257),
    (8,51,257),(17,96,204),(10,51,257),(30,32,257),(12,51,257),(15,51,255),(15,51,256),(16,51,256),
    (34,34,256),(17,68,240),(5,64,257),(20,51,256),(30,128,170),(8,64,257),(5,68,257),(10,64,257),
    (15,60,257),(8,68,257),(15,64,255),(10,68,257),(16,64,256),(12,68,257),(15,51,272),(15,68,256),
    (15,85,240),(16,85,240),(5,80,257),(15,136,192),(16,136,192),(3,85,257),(4,85,257),(10,80,257),
    (6,85,257),(8,85,256),(10,85,255),(10,85,256),(12,85,255),(12,85,256),(17,17,320),(15,68,272),
    (16,68,272)]
  have checked : ∀ i : Fin rows.length, let (a,b,c) := rows.get i
    0 < a ∧ 0 < b ∧ a < c ∧ a+b+c=300+i.val ∧ a.totient*b.totient*c.totient=32^3 := by
    decide +kernel
  refine propagate_band (a:=51) (b:=102) (T:=32) (L:=300) (U:=356)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) ?_ r n lo hi
  intro v hv hv'
  refine triple_seed 32 300 rows checked v hv ?_
  have size : rows.length=57 := by decide +kernel
  rw [size]
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma band6 (r n : ℕ) (lo : 81+7*r ≤ n) (hi : n ≤ 98+18*r) :
    ∃ l : List ℕ, l.length=3+r ∧ l.sum=n ∧ (∀ v ∈ l, 0 < v) ∧
      (∃ x ∈ l, ∃ y ∈ l, x ≠ y) ∧ (l.map Nat.totient).prod=6^(3+r) := by
  let rows : List (ℕ × ℕ × ℕ) := [
    (1,26,54),(1,7,74),(1,28,54),(1,7,76),(2,7,76),(1,9,76),(1,5,81),(2,5,81),
    (1,14,74),(1,8,81),(1,14,76),(1,10,81),(1,18,74),(1,12,81),(1,18,76),(2,18,76),
    (1,42,54),(2,42,54)]
  have checked : ∀ i : Fin rows.length, let (a,b,c) := rows.get i
    0 < a ∧ 0 < b ∧ a < c ∧ a+b+c=81+i.val ∧ a.totient*b.totient*c.totient=6^3 := by
    decide +kernel
  refine propagate_band (a:=7) (b:=18) (T:=6) (L:=81) (U:=98)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) ?_ r n lo hi
  intro v hv hv'
  refine triple_seed 6 81 rows checked v hv ?_
  have size : rows.length=18 := by decide +kernel
  rw [size]
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma band4 (r n : ℕ) (lo : 20+5*r ≤ n) (hi : n ≤ 62+12*r) :
    ∃ l : List ℕ, l.length=3+r ∧ l.sum=n ∧ (∀ v ∈ l, 0 < v) ∧
      (∃ x ∈ l, ∃ y ∈ l, x ≠ y) ∧ (l.map Nat.totient).prod=4^(3+r) := by
  let rows : List (ℕ × ℕ × ℕ) := [
    (5,5,10),(5,8,8),(5,5,12),(1,5,17),(2,5,17),(4,4,17),(1,8,17),(2,8,17),
    (1,10,17),(2,10,17),(1,12,17),(1,15,15),(1,15,16),(1,16,16),(2,16,16),(3,8,24),
    (1,15,20),(1,16,20),(1,5,32),(2,5,32),(1,5,34),(1,8,32),(2,8,32),(1,8,34),
    (2,8,34),(1,10,34),(1,5,40),(1,12,34),(2,12,34),(1,8,40),(2,8,40),(1,10,40),
    (2,10,40),(1,12,40),(1,5,48),(1,3,51),(1,4,51),(1,8,48),(1,6,51),(1,10,48),
    (2,10,48),(1,12,48),(2,12,48)]
  have checked : ∀ i : Fin rows.length, let (a,b,c) := rows.get i
    0 < a ∧ 0 < b ∧ a < c ∧ a+b+c=20+i.val ∧ a.totient*b.totient*c.totient=4^3 := by
    decide +kernel
  refine propagate_band (a:=5) (b:=12) (T:=4) (L:=20) (U:=62)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) ?_ r n lo hi
  intro v hv hv'
  refine triple_seed 4 20 rows checked v hv ?_
  have size : rows.length=43 := by decide +kernel
  rw [size]
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma band20 (r n : ℕ) (lo : 235+50*r ≤ n) (hi : n ≤ 251+66*r) :
    ∃ l : List ℕ, l.length=3+r ∧ l.sum=n ∧ (∀ v ∈ l, 0 < v) ∧
      (∃ x ∈ l, ∃ y ∈ l, x ≠ y) ∧ (l.map Nat.totient).prod=20^(3+r) := by
  let rows : List (ℕ × ℕ × ℕ) := [
    (8,25,202),(3,101,132),(4,101,132),(3,110,125),(4,110,125),(5,33,202),(6,110,125),(11,11,220),
    (8,33,202),(20,22,202),(10,33,202),(3,41,202),(4,41,202),(22,24,202),(1,123,125),(2,123,125),
    (5,44,202)]
  have checked : ∀ i : Fin rows.length, let (a,b,c) := rows.get i
    0 < a ∧ 0 < b ∧ a < c ∧ a+b+c=235+i.val ∧ a.totient*b.totient*c.totient=20^3 := by
    decide +kernel
  refine propagate_band (a:=50) (b:=66) (T:=20) (L:=235) (U:=251)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) ?_ r n lo hi
  intro v hv hv'
  refine triple_seed 20 235 rows checked v hv ?_
  have size : rows.length=17 := by decide +kernel
  rw [size]
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma band40 (r n : ℕ) (lo : 208+41*r ≤ n) (hi : n ≤ 226+55*r) :
    ∃ l : List ℕ, l.length=3+r ∧ l.sum=n ∧ (∀ v ∈ l, 0 < v) ∧
      (∃ x ∈ l, ∃ y ∈ l, x ≠ y) ∧ (l.map Nat.totient).prod=40^(3+r) := by
  let rows : List (ℕ × ℕ × ℕ) := [
    (22,85,101),(33,51,125),(34,75,101),(33,55,123),(32,55,125),(44,68,101),(25,64,125),(32,82,101),
    (40,75,101),(17,75,125),(17,100,101),(50,68,101),(40,55,125),(11,85,125),(25,96,101),(25,75,123),
    (17,82,125),(44,80,101),(33,68,125)]
  have checked : ∀ i : Fin rows.length, let (a,b,c) := rows.get i
    0 < a ∧ 0 < b ∧ a < c ∧ a+b+c=208+i.val ∧ a.totient*b.totient*c.totient=40^3 := by
    decide +kernel
  refine propagate_band (a:=41) (b:=55) (T:=40) (L:=208) (U:=226)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) ?_ r n lo hi
  intro v hv hv'
  refine triple_seed 40 208 rows checked v hv ?_
  have size : rows.length=19 := by decide +kernel
  rw [size]
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma band12 (r n : ℕ) (lo : 50+13*r ≤ n) (hi : n ≤ 370+42*r) :
    ∃ l : List ℕ, l.length=3+r ∧ l.sum=n ∧ (∀ v ∈ l, 0 < v) ∧
      (∃ x ∈ l, ∃ y ∈ l, x ≠ y) ∧ (l.map Nat.totient).prod=12^(3+r) := by
  let rows : List (ℕ × ℕ × ℕ) := [
    (14,17,19),(7,17,27),(13,13,26),(9,17,27),(13,13,28),(5,13,37),(13,16,27),(9,13,35),
    (7,19,32),(5,19,35),(7,16,37),(9,13,39),(7,17,38),(5,19,39),(7,20,37),(7,13,45),
    (7,19,40),(5,27,35),(5,26,37),(5,19,45),(5,28,37),(5,27,39),(7,13,52),(7,21,45),
    (7,19,48),(3,35,37),(4,35,37),(5,27,45),(5,35,38),(3,37,39),(4,37,39),(5,13,63),
    (5,38,39),(5,21,57),(5,27,52),(3,37,45),(4,37,45),(3,19,65),(4,19,65),(3,13,73),
    (4,13,73),(7,28,56),(3,37,52),(4,37,52),(5,13,76),(3,27,65),(3,37,56),(3,21,73),
    (4,21,73),(3,39,57),(4,39,57),(3,17,81),(3,26,73),(1,37,65),(2,37,65),(3,39,63),
    (3,38,65),(3,13,91),(4,13,91),(1,35,73),(2,35,73),(3,13,95),(3,35,74),(1,39,73),
    (2,39,73),(3,21,91),(3,32,81),(1,19,97),(2,19,97),(1,45,73),(2,45,73),(4,26,91),
    (3,28,91),(1,57,65),(2,57,65),(1,27,97),(1,52,73),(1,17,109),(2,17,109),(1,63,65),
    (1,56,73),(1,35,95),(2,35,95),(1,51,81),(2,51,81),(1,39,95),(1,38,97),(1,45,91),
    (2,45,91),(1,19,119),(1,65,74),(1,45,95),(1,32,109),(1,37,105),(1,34,109),(2,34,109),
    (1,64,81),(1,27,119),(1,52,95),(2,52,95),(1,37,112),(1,17,133),(1,54,97),(1,35,117),
    (2,35,117),(3,74,78),(3,20,133),(1,39,117),(1,38,119),(2,38,119),(3,24,133),(3,54,104),
    (1,57,104),(1,45,117),(1,52,111),(2,52,111),(1,32,133),(2,32,133),(1,34,133),(1,63,105),
    (1,52,117),(1,35,135),(2,35,135),(1,19,153),(1,40,133),(1,39,135),(1,63,112),(2,63,112),
    (1,37,140),(1,74,104),(1,65,114),(1,27,153),(1,35,146),(2,35,146),(1,35,148),(2,35,148),
    (1,39,146),(1,74,112),(1,35,152),(1,17,171),(1,72,117),(2,72,117),(1,38,153),(2,38,153),
    (1,37,156),(2,37,156),(1,78,117),(2,78,117),(1,45,152),(1,13,185),(2,13,185),(1,52,148),
    (1,57,144),(1,56,146),(1,32,171),(1,52,152),(1,34,171),(1,17,189),(1,54,153),(1,56,152),
    (2,56,152),(3,26,182),(1,26,185),(1,104,108),(1,19,194),(1,19,195),(2,19,195),(1,70,146),
    (1,35,182),(1,70,148),(1,48,171),(1,72,148),(1,27,194),(1,27,195),(1,34,189),(1,72,152),
    (1,35,190),(1,64,162),(1,19,208),(2,19,208),(1,39,190),(1,68,162),(1,60,171),(1,13,219),
    (1,38,195),(1,52,182),(1,17,218),(1,84,152),(1,48,189),(1,56,182),(2,56,182),(1,21,219),
    (2,21,219),(1,52,190),(1,19,224),(1,76,168),(1,26,219),(1,38,208),(1,28,219),(1,54,194),
    (1,54,195),(1,32,218),(1,27,224),(1,34,218),(2,34,218),(1,72,182),(1,36,219),(1,76,180),
    (1,19,238),(1,40,218),(2,40,218),(1,70,190),(1,39,222),(1,15,247),(1,16,247),(1,102,162),
    (1,27,238),(1,48,218),(1,20,247),(1,52,216),(1,35,234),(1,114,156),(1,24,247),(1,56,216),
    (1,39,234),(1,15,259),(1,16,259),(1,38,238),(1,30,247),(1,54,224),(1,19,260),(1,52,228),
    (2,52,228),(1,114,168),(1,17,266),(1,56,228),(2,56,228),(1,13,273),(1,27,260),(1,72,216),
    (1,30,259),(1,56,234),(1,39,252),(1,54,238),(2,54,238),(1,21,273),(2,21,273),(3,9,285),
    (1,45,252),(1,13,285),(1,19,280),(1,34,266),(1,28,273),(2,28,273),(3,9,292),(1,52,252),
    (1,13,292),(1,21,285),(1,19,288),(1,56,252),(1,13,296),(2,13,296),(1,26,285),(1,78,234),
    (1,21,292),(1,48,266),(1,27,288),(2,27,288),(1,13,304),(1,26,292),(2,26,292),(1,28,292),
    (1,36,285),(1,26,296),(2,26,296),(1,28,296),(1,19,306),(1,38,288),(1,42,285),(1,13,315),
    (2,13,315),(1,7,323),(1,19,312),(1,9,323),(1,27,306),(1,42,292),(2,42,292),(1,21,315),
    (1,14,323),(1,42,296),(1,27,312),(1,36,304),(1,17,324),(1,15,327),(1,16,327),(1,38,306),
    (2,38,306),(1,42,304),(1,20,327),(1,15,333),(1,16,333),(1,38,312),(1,24,327),(2,24,327),
    (1,20,333),(1,84,270),(1,19,336),(1,32,324),(1,24,333),(1,34,324),(1,17,342),(1,54,306),
    (2,54,306),(4,8,351),(1,27,336),(1,40,324),(2,40,324),(1,15,351),(1,16,351),(2,16,351),
    (4,24,342)]
  have checked : ∀ i : Fin rows.length, let (a,b,c) := rows.get i
    0 < a ∧ 0 < b ∧ a < c ∧ a+b+c=50+i.val ∧ a.totient*b.totient*c.totient=12^3 := by
    decide +kernel
  refine propagate_band (a:=13) (b:=42) (T:=12) (L:=50) (U:=370)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) ?_ r n lo hi
  intro v hv hv'
  refine triple_seed 12 50 rows checked v hv ?_
  have size : rows.length=321 := by decide +kernel
  rw [size]
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma band2 (r n : ℕ) (lo : 9+3*r ≤ n) (hi : n ≤ 20+6*r) :
    ∃ l : List ℕ, l.length=3+r ∧ l.sum=n ∧ (∀ v ∈ l, 0 < v) ∧
      (∃ x ∈ l, ∃ y ∈ l, x ≠ y) ∧ (l.map Nat.totient).prod=2^(3+r) := by
  let rows : List (ℕ × ℕ × ℕ) := [
    (1,3,5),(1,4,5),(2,4,5),(1,3,8),(1,4,8),(1,3,10),(1,4,10),(1,3,12),
    (1,1,15),(1,1,16),(1,2,16),(2,2,16)]
  have checked : ∀ i : Fin rows.length, let (a,b,c) := rows.get i
    0 < a ∧ 0 < b ∧ a < c ∧ a+b+c=9+i.val ∧ a.totient*b.totient*c.totient=2^3 := by
    decide +kernel
  refine propagate_band (a:=3) (b:=6) (T:=2) (L:=9) (U:=20)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) ?_ r n lo hi
  intro v hv hv'
  refine triple_seed 2 9 rows checked v hv ?_
  have size : rows.length=12 := by decide +kernel
  rw [size]
  omega

/- Every arity, including three, is covered throughout this interval. -/
set_option maxHeartbeats 2000000 in
lemma linear_range (k n : ℕ) (hk : 3 ≤ k) (lo : 3*k ≤ n) (hi : n ≤ 100*k) :
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i=n ∧
      (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, (x i).totient=t^k := by
  let r := k-3
  have kr : 3+r=k := by dsimp [r]; omega
  have cover :
    (300+51*r ≤ n ∧ n ≤ 356+102*r) ∨
    (81+7*r ≤ n ∧ n ≤ 98+18*r) ∨
    (20+5*r ≤ n ∧ n ≤ 62+12*r) ∨
    (235+50*r ≤ n ∧ n ≤ 251+66*r) ∨
    (208+41*r ≤ n ∧ n ≤ 226+55*r) ∨
    (50+13*r ≤ n ∧ n ≤ 370+42*r) ∨
    (9+3*r ≤ n ∧ n ≤ 20+6*r) := by dsimp [r]; omega
  rcases cover with h|h|h|h|h|h|h
  · obtain ⟨l,hl,hs,pos,⟨a,ma,b,mb,ne⟩,prod⟩ := band32 r n h.1 h.2
    exact index_parts l (hl.trans kr) hs pos ma mb ne (t:=32) (by simpa only [kr] using prod)
  · obtain ⟨l,hl,hs,pos,⟨a,ma,b,mb,ne⟩,prod⟩ := band6 r n h.1 h.2
    exact index_parts l (hl.trans kr) hs pos ma mb ne (t:=6) (by simpa only [kr] using prod)
  · obtain ⟨l,hl,hs,pos,⟨a,ma,b,mb,ne⟩,prod⟩ := band4 r n h.1 h.2
    exact index_parts l (hl.trans kr) hs pos ma mb ne (t:=4) (by simpa only [kr] using prod)
  · obtain ⟨l,hl,hs,pos,⟨a,ma,b,mb,ne⟩,prod⟩ := band20 r n h.1 h.2
    exact index_parts l (hl.trans kr) hs pos ma mb ne (t:=20) (by simpa only [kr] using prod)
  · obtain ⟨l,hl,hs,pos,⟨a,ma,b,mb,ne⟩,prod⟩ := band40 r n h.1 h.2
    exact index_parts l (hl.trans kr) hs pos ma mb ne (t:=40) (by simpa only [kr] using prod)
  · obtain ⟨l,hl,hs,pos,⟨a,ma,b,mb,ne⟩,prod⟩ := band12 r n h.1 h.2
    exact index_parts l (hl.trans kr) hs pos ma mb ne (t:=12) (by simpa only [kr] using prod)
  · obtain ⟨l,hl,hs,pos,⟨a,ma,b,mb,ne⟩,prod⟩ := band2 r n h.1 h.2
    exact index_parts l (hl.trans kr) hs pos ma mb ne (t:=2) (by simpa only [kr] using prod)

lemma lift_large_prime {k m p : ℕ} (hp : p.Prime) (large : m+1 < p+k)
    (represented : ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = m ∧ (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, (x i).totient = t^k) :
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = p*m ∧ (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, (x i).totient = t^k := by
  obtain ⟨x,pos,hs,⟨a,b,ne⟩,t,prod⟩ := represented
  have rest : ∑ j, (x j-1+1) = m := by
    have eq (j) : x j-1+1=x j := Nat.sub_add_cancel (pos j)
    simpa only [eq] using hs
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.mul_one] at rest
  change (∑ j, (x j-1))+k=m at rest
  have val (i : Fin k) : (p*x i).totient=p.totient*(x i).totient := by
    have le : x i-1 ≤ ∑ j, (x j-1) :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (x j-1)) (Finset.mem_univ i)
    have xi := pos i
    apply Nat.totient_mul
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have := Nat.le_of_dvd (pos i) hd
    omega
  refine ⟨fun i => p*x i,fun i => Nat.mul_pos hp.pos (pos i),?_,
    ⟨a,b,fun eq => ne (Nat.eq_of_mul_eq_mul_left hp.pos eq)⟩,p.totient*t,?_⟩
  · rw [← Finset.mul_sum,hs]
  · simp_rw [val]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,prod,mul_pow]

lemma ones_and_twos {k m : ℕ} (lo : k < m) (hi : m < 2*k) :
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = m ∧ (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, (x i).totient = t^k := by
  let l := List.replicate (2*k-m) 1 ++ List.replicate (m-k) 2
  have nz1 : 2*k-m ≠ 0 := by omega
  have nz2 : m-k ≠ 0 := by omega
  have len : l.length=k := by simp [l]; omega
  have sum : l.sum=m := by simp [l]; omega
  apply index_parts (t:=1) l len sum (a:=1) (b:=2)
  · intro v hv
    simp [l,nz1,nz2] at hv
    omega
  · simp [l,nz1]
  · simp [l,nz2]
  · decide
  · simp [l]

/-- The cofactor of a large prime falls into one of the two short intervals
where an existing representation cannot already be lifted from the cofactor. -/
def H1 : Prop :=
  ∀ k p m : ℕ, 3 ≤ k → p.Prime → 0 < m → m+1 < p+k →
    (m ≤ k ∨ (2*k ≤ m ∧ m < 3*k)) → 100*k < p*m →
    (700 ≤ k → ∀ q : ℕ, q ∣ p*m → 6*k < q → 2^(k/3) < q) →
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = p*m ∧ (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, (x i).totient = t^k

/-- Every prime factor is small relative to its cofactor. Both the linear
interval and multiples of the exponential interval have already been removed. -/
def H2 : Prop :=
  ∀ k n : ℕ, 3 ≤ k → 100*k < n →
    (∀ p m : ℕ, p.Prime → n=p*m → p+k ≤ m+1) →
    (700 ≤ k → ∀ q : ℕ, q ∣ n → 6*k < q → 2^(k/3) < q) →
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧ (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, (x i).totient = t^k

theorem main : H1 → H2 → OMA.R_oeis_a233386_R1.H2 := by
  intro short smooth k n hk hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 100*k
    · exact linear_range k n hk (by omega) small
    by_cases found : ∃ q : ℕ, 700 ≤ k ∧ q ∣ n ∧ 6*k < q ∧ q ≤ 2^(k/3)
    · obtain ⟨q,bigk,⟨d,eq⟩,lo,hi⟩ := found
      have hd : 0 < d := by
        by_contra! zero
        have : d=0 := by omega
        simp [this] at eq
        omega
      have ans := exponential_dilates bigk lo hi hd
      simpa only [Nat.mul_comm d q,← eq] using ans
    have excluded : 700 ≤ k → ∀ q : ℕ, q ∣ n → 6*k < q → 2^(k/3) < q := by
      intro bigk q divisor lo
      by_contra! hi
      exact found ⟨q,bigk,divisor,lo,hi⟩
    by_cases factor : ∃ p m : ℕ, p.Prime ∧ n=p*m ∧ m+1 < p+k
    · obtain ⟨p,m,hp,eq,large⟩ := factor
      have mp : 0 < m := by
        by_contra! zero
        have : m=0 := by omega
        simp [this] at eq
        omega
      have less : m < n := by
        rw [eq]
        have two := hp.two_le
        nlinarith [Nat.mul_le_mul_right m two]
      rw [eq]
      by_cases low : m < 3*k
      · by_cases mid : k < m ∧ m < 2*k
        · exact lift_large_prime hp large (ones_and_twos mid.1 mid.2)
        · apply short k p m hk hp mp large (by omega) (by omega)
          simpa only [←eq] using excluded
      · apply lift_large_prime hp large
        by_cases nearby : m ≤ 100*k
        · exact linear_range k m hk (by omega) nearby
        · exact ih m less (by omega)
    · apply smooth k n hk (by omega) _ excluded
      intro p m prime eq
      by_contra! large
      exact factor ⟨p,m,prime,eq,large⟩

end OMA.R_oeis_a233386_R1_H2_R1
