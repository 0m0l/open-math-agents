import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1_H1_R1

/-!
The distinguished prime 11 accounts for one ternary factor in its successor.
Restore the six known small primes and split the remaining search according to
whether 17 is present. Separate integer certificates check the 9,672 and 66,480
successor states. The finite component approach follows NonEstSpes in PR 44930,
the partition by drdedge, and MacChan1203's cofactor reduction in PR 56537.
-/

section

/- Remove a fixed set of primes from a successor-product divisibility and its
associated interval for the product of successor ratios. -/

namespace OMA.UnitStrip
open Finset

abbrev succProd (S : Finset ℕ) : ℕ := ∏ p ∈ S, (p+1)
abbrev primeProd (S : Finset ℕ) : ℕ := ∏ p ∈ S, p
abbrev weight (S : Finset ℕ) : ℚ := ∏ p ∈ S, (((p:ℚ)+1)/p)

private theorem splitProd {M : Type*} [CommMonoid M] {X Q : Finset ℕ}
    (hX : X ⊆ Q) (f : ℕ → M) :
    (∏ p ∈ Q, f p) = (∏ p ∈ X, f p) * (∏ p ∈ Q \ X, f p) := by
  rw [mul_comm, Finset.prod_sdiff hX]

theorem tail_dvd {Q X : Finset ℕ} {g K N d : ℕ}
    (hX : X⊆Q) (gpos : 0<g) (gdiv : g ∣ succProd X)
    (eq : 81*primeProd X=g*(9*K))
    (h : d*succProd Q ∣ 2^N*81*primeProd Q) :
    d*succProd (Q\X) ∣ 2^N*9*K*primeProd (Q\X) := by
  have hs : succProd Q = succProd X * succProd (Q\X) := splitProd hX (·+1)
  have hp : primeProd Q = primeProd X * primeProd (Q\X) := splitProd hX id
  apply Nat.dvd_of_mul_dvd_mul_left gpos
  calc
    g*(d*succProd (Q\X)) ∣ succProd X*(d*succProd (Q\X)) :=
      Nat.mul_dvd_mul_right gdiv _
    _ = d*succProd Q := by rw [hs]; ring
    _ ∣ 2^N*81*primeProd Q := h
    _ = 2^N*(81*primeProd X)*primeProd (Q\X) := by rw [hp]; ring
    _ = g*(2^N*9*K*primeProd (Q\X)) := by rw [eq]; ring

theorem restore_dvd {Q X : Finset ℕ} {g b K N d : ℕ}
    (hX : X⊆Q) (hpow : succProd X=2^b*g)
    (eq : 81*primeProd X=g*(9*K))
    (h : d*succProd (Q\X) ∣ 2^N*9*K*primeProd (Q\X)) :
    d*succProd Q ∣ 2^(N+b)*81*primeProd Q := by
  have hs : succProd Q = succProd X * succProd (Q\X) := splitProd hX (·+1)
  have hp : primeProd Q = primeProd X * primeProd (Q\X) := splitProd hX id
  calc
    d*succProd Q = (2^b*g)*(d*succProd (Q\X)) := by rw [hs,hpow]; ring
    _ ∣ (2^b*g)*(2^N*9*K*primeProd (Q\X)) := Nat.mul_dvd_mul_left _ h
    _ = 2^(N+b)*(g*(9*K))*primeProd (Q\X) := by rw [pow_add]; ring
    _ = 2^(N+b)*81*primeProd Q := by rw [← eq,hp]; ring

theorem unmark_eleven {V : Finset ℕ} {N : ℕ} :
    (11*succProd V ∣ 2^N*9*84227*primeProd V) ↔
      succProd V ∣ 2^N*9*7657*primeProd V := by
  have eq : 2^N*9*84227*primeProd V=11*(2^N*9*7657*primeProd V) := by ring
  rw [eq]
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide),Nat.mul_dvd_mul_left _⟩

theorem window_iff {Q X : Finset ℕ} {scale T : ℚ}
    (hX : X⊆Q) (hpos : 0<weight X) (heq : (243/128:ℚ)=weight X*T) :
    ((243/128:ℚ)*scale ≤ weight Q ∧ weight Q < 243/128) ↔
      (T*scale ≤ weight (Q\X) ∧ weight (Q\X) < T) := by
  have hw : weight Q = weight X * weight (Q\X) := splitProd hX (fun p => ((p:ℚ)+1)/p)
  rw [hw,heq,mul_assoc,mul_le_mul_iff_right₀ hpos,mul_lt_mul_iff_right₀ hpos]

theorem tail_window {Q X : Finset ℕ} {scale T : ℚ}
    (hX : X⊆Q) (hpos : 0<weight X) (heq : (243/128:ℚ)=weight X*T)
    (lo : (243/128:ℚ)*scale ≤ weight Q) (hi : weight Q < 243/128) :
    T*scale ≤ weight (Q\X) ∧ weight (Q\X) < T :=
  (window_iff hX hpos heq).mp ⟨lo,hi⟩

end OMA.UnitStrip

end

section

/- Remove the known primes from the numerical completion problem in #69061.
The four ratios are the original target divided by the successor ratio of
the indicated fixed set. The natural divisibilities already incorporate
the two factors of three supplied by 5+1 and 11+1. -/
namespace OMA.UnitStrip
open Finset

def H1 : Prop :=
  ∀ (V : Finset ℕ) (N : ℕ),
    (∀p∈V,p.Prime ∧ (p=17 ∨ 32≤p) ∧ p∉({137,547}:Finset ℕ)) →
    (∏p∈V,(p+1)) ∣ 2^N*9*7657*(∏p∈V,p) →
    (2274129/2097152:ℚ)*((2^90:ℚ)/(2^90+1)) ≤ (∏p∈V,(((p:ℚ)+1)/p)) →
    (∏p∈V,(((p:ℚ)+1)/p)) < (2274129/2097152:ℚ) → False

end OMA.UnitStrip

end

section

/- Reverse the four head removals for the positive numerical certificates.
The callback only needs the original problem on its own prefix. Restoring
the head increases N by its exact two-adic cost. -/
namespace OMA.UnitStrip
open Finset

private theorem restored_sets {A V : Finset ℕ} {floor : ℕ → Prop}
    (small : ∀p∈A,¬floor p)
    (goodHead : ∀p∈A,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ))
    (valid : ∀p∈V,p.Prime ∧ floor p ∧ p∉({137,547}:Finset ℕ))
    (high : ∀p,floor p → 3<p ∧ p≠23) :
    A⊆A∪V ∧ (A∪V)\A=V ∧ ∀p∈A∪V,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ) := by
  have disjoint : Disjoint V A := disjoint_left.mpr fun p hpV hpA => small p hpA (valid p hpV).2.1
  refine ⟨subset_union_left,?_,?_⟩
  · ext p
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h=>h.1.resolve_left h.2,fun h=>⟨Or.inr h,disjoint_left.mp disjoint h⟩⟩
  · intro p hp
    rcases mem_union.mp hp with inA|inV
    · exact goodHead p inA
    · obtain ⟨prime,fp,ex⟩ := valid p inV
      obtain ⟨gt,ne⟩ := high p fp
      exact ⟨prime,gt,fun bad=>(mem_insert.mp bad).elim ne ex⟩

theorem back_eleven
    (close : ∀(Q : Finset ℕ) (N : ℕ),
      ({5,7,11,13,19,31}:Finset ℕ)⊆Q → (∀p∈Q\({5,7,11,13,19,31}:Finset ℕ),(p=17 ∨ 32≤p)) →
      (∀p∈Q,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) →
      11∈Q →
      11*succProd Q ∣ 2^N*81*primeProd Q →
      (243/128:ℚ)*((2^90:ℚ)/(2^90+1)) ≤ weight Q → weight Q < 243/128 → False) : H1 := by
  intro V N valid budget low upper
  let Q := ({5,7,11,13,19,31}:Finset ℕ)∪V
  obtain ⟨sub,rem,good⟩ := restored_sets (A:=({5,7,11,13,19,31}:Finset ℕ)) (V:=V) (floor:=fun p=>(p=17 ∨ 32≤p))
    (by decide +kernel) (by decide +kernel) valid (by intro p hp; omega)
  change ({5,7,11,13,19,31}:Finset ℕ)⊆Q at sub
  change Q\({5,7,11,13,19,31}:Finset ℕ)=V at rem
  change ∀p∈Q,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ) at good
  have lower : ∀p∈Q\({5,7,11,13,19,31}:Finset ℕ),(p=17 ∨ 32≤p) := by rw [rem]; exact fun p hp=>(valid p hp).2.1
  have hmark : 11∈Q := sub (by decide : 11∈({5,7,11,13,19,31}:Finset ℕ))
  have tail : 11*succProd (Q\({5,7,11,13,19,31}:Finset ℕ)) ∣ 2^N*9*84227*primeProd (Q\({5,7,11,13,19,31}:Finset ℕ)) := by
    rw [rem]; exact unmark_eleven.mpr budget
  have div := restore_dvd (g:=315) (b:=14) sub (by decide +kernel) (by decide +kernel) tail
  have wt := window_iff (scale:=((2^90:ℚ)/(2^90+1))) (T:=(2274129/2097152:ℚ)) sub
    (by decide +kernel) (by decide +kernel)
  rw [rem] at wt
  obtain ⟨l,u⟩ := wt.mpr ⟨low,upper⟩
  exact close Q (N+14) sub lower good hmark div l u

end OMA.UnitStrip

end

section

/- The merged Search243 prefix language with its two-special-root pruning leaf disabled. -/

open Finset

namespace Search243
def products (B : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | q :: qs =>
    let ds := products B qs
    ds ++ ((ds.map (q * ·)).filter (· ≤ B))

def firstDouble (N : ℕ) : ℕ → ℕ → ℕ
  | 0,b => b
  | f+1,b => if N ≤ b then b else firstDouble N f (2*b)

def raw (N k : ℕ) (O : List ℕ) : List ℕ :=
  (products N O).flatMap fun z => ((List.range (k+1)).map fun j =>
    firstDouble (N+1) (2*N).log2 (2*(3^j*z)) - 1)
def avail (X : List ℕ) := X.filter fun q => X.all fun p => (p+1)%q != 0
def cost (n : ℕ) : ℕ := if n%27=0 then 3 else if n%9=0 then 2 else if n%3=0 then 1 else 0
def budget (X : List ℕ) : ℕ := 3 - (X.map fun p => cost (p+1)).sum
def score (X : List ℕ) : ℕ := budget X + ((avail X).filter fun q =>
  q%3==2 || (q%3==1 && q%8==3 && decide (44≤q))).length
def num (X : List ℕ) : ℕ := (X.map (·+1)).prod
def goodUpper (X : List ℕ) (N : ℕ) : Prop :=
  128*(2^64+1)*num X*(N+1)^((avail X).length+budget X+1) <
  243*2^64*X.prod*(N-1)^((avail X).length+budget X)*(N-3)

instance (X : List ℕ) (N : ℕ) : Decidable (goodUpper X N) := by unfold goodUpper; infer_instance

inductive Cert where
  | cap | over | under
  | jump (M : ℕ) (factors : List ℕ) (next : Cert)
  | split (yes no : Cert)

def screen (N M : ℕ) (fs : List ℕ) (p : ℕ) : Bool :=
  decide (p<N ∨ M≤p ∨ p=23 ∨ p=137 ∨ p=547) ||
  fs.any fun d => decide (1<d ∧ d<p ∧ p%d=0)

def check (X : List ℕ) (N : ℕ) : Cert → Bool
  | .cap => false
  | .over => decide (243*X.prod ≤ 128*num X)
  | .under => decide (goodUpper X N)
  | .jump M fs t => decide (N≤M ∧ M≤2*N-1) &&
      (raw N (budget X) (avail X)).all (screen N M fs) && check X M t
  | .split a b => check (N::X) (N+1) a && check X (N+1) b

end Search243

namespace Search243
open Finset

/-- Products of subsets of a list, restricted as they are generated. -/

theorem mem_products {B : ℕ} (O : List ℕ) (F : Finset ℕ)
    (sub : ∀ p ∈ F, p ∈ O) (pos : ∀ p ∈ F, 0<p)
    (cap : ∏ p ∈ F,p ≤ B) : (∏ p ∈ F,p) ∈ products B O := by
  induction O generalizing F with
  | nil =>
    have nil : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by simpa using sub p hp
    simp [nil,products]
  | cons q qs ih =>
    by_cases hq : q ∈ F
    · have ss : ∀ p ∈ F.erase q, p ∈ qs := by
        intro p hp
        exact (List.mem_cons.mp (sub p (mem_of_mem_erase hp))).resolve_left (ne_of_mem_erase hp)
      have eq := Finset.mul_prod_erase F (fun p : ℕ => p) hq
      have hle : ∏ p ∈ F.erase q,p ≤ ∏ p ∈ F,p := by
        rw [← eq]
        exact Nat.le_mul_of_pos_left _ (pos q hq)
      have hm := ih (F.erase q) ss (fun p hp => pos p (mem_of_mem_erase hp)) (hle.trans cap)
      apply List.mem_append_right _ (List.mem_filter.mpr ⟨?_,by simpa using cap⟩)
      exact List.mem_map.mpr ⟨_,hm,eq⟩
    · apply List.mem_append_left
      apply ih F _ pos cap
      intro p hp
      exact (List.mem_cons.mp (sub p hp)).resolve_left (fun eq => hq (eq ▸ hp))

/-- All doubles of b, in increasing order until the first one reaching N.
Only the first can occur in [N,2N). -/

theorem firstDouble_eq {b N i f : ℕ} (hf : i ≤ f)
    (lo : N ≤ 2^i*b) (hi : 2^i*b < 2*N) : firstDouble N f b = 2^i*b := by
  induction i generalizing f b with
  | zero =>
    simp only [pow_zero,one_mul] at *
    cases f <;> simp [firstDouble,lo]
  | succ i ih =>
    cases f with
    | zero => omega
    | succ f =>
      have hb : b < N := by
        have hp : 1 ≤ 2^i := Nat.one_le_pow _ _ (by decide)
        rw [pow_succ] at hi
        nlinarith
      rw [firstDouble,if_neg (by omega : ¬ N ≤ b)]
      rw [show 2^(i+1)*b = 2^i*(2*b) from by ring] at *
      exact ih (by omega) lo hi


theorem mem_raw {N k j i z p : ℕ} {O : List ℕ}
    (hN : N ≤ p) (hhi : p < 2*N-1) (hj : j ≤ k) (hi : 0 < i)
    (hz : z ∈ products N O) (eq : p+1=2^i*(3^j*z)) : p ∈ raw N k O := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have pos : 0 < 3^j*z := by by_contra! h; rw [show 3^j*z=0 from by omega, mul_zero] at eq; omega
  have e : 2^i*(2*(3^j*z)) = p+1 := by rw [eq,pow_succ]; ring
  have hpow : 2^i ≤ 2*N := (Nat.le_mul_of_pos_right _ (by positivity : 0<2*(3^j*z))).trans (by omega)
  have hf : i ≤ (2*N).log2 := (Nat.le_log2 (by omega)).mpr hpow
  have hh := firstDouble_eq (b:=2*(3^j*z)) hf (by omega : N+1≤2^i*(2*(3^j*z)))
    (by omega : 2^i*(2*(3^j*z))<2*(N+1))
  apply List.mem_flatMap.mpr
  refine ⟨z,hz,List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),?_⟩⟩
  omega

end Search243

namespace Search243
open Finset
theorem shape {O : List ℕ} {k N p : ℕ} (hp : p.Prime) (hl : N ≤ p) (hN : 4≤N)
    (hu : p<2*N-1) (hk : (p+1).factorization 3 ≤ k)
    (small : ∀ c, c.Prime → 5≤c → c ∣ p+1 → c∈O ∧ (p+1).factorization c=1) :
    p ∈ raw N k O := by
  classical
  let n := p+1
  let F := n.primeFactors.filter fun q => q≠2 ∧ q≠3
  have hn : n ≠ 0 := by dsimp [n]; omega
  have primeF {c} (hc : c ∈ F) : c.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hc).1
  have hF {c} (hc : c ∈ F) : c ∈ O ∧ n.factorization c=1 := by
    obtain ⟨hpc,h2,h3⟩ := mem_filter.mp hc
    exact small c (primeF hc) (by have := (primeF hc).two_le; have := (primeF hc).eq_two_or_odd; omega)
      (Nat.dvd_of_mem_primeFactors hpc)
  have n2 : 2 ∉ F := by simp [F]
  have n3 : 3 ∉ F := by simp [F]
  have df := Nat.prod_primeFactors_pow_factorization hn
  have en : n.primeFactors ⊆ insert 2 (insert 3 F) := by
    intro c hc
    by_cases h2 : c=2
    · simp [h2]
    by_cases h3 : c=3
    · simp [h3]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hc,h2,h3⟩))
  have pe := Finset.prod_subset (f:=fun c => c^n.factorization c) en (by
    intro c _ hn'
    have z : n.factorization c = 0 := by simpa [← Finsupp.notMem_support_iff] using hn'
    simp [z])
  have split : n = 2^n.factorization 2*(3^n.factorization 3*(∏ c ∈ F,c)) := by
    calc
      n = _ := df.trans pe
      _ = _ := by
        rw [prod_insert (by simp [n2]),prod_insert n3]
        congr 2
        exact prod_congr rfl fun c hc => by simp [(hF hc).2]
  have even : 2 ∣ n := by
    obtain ⟨a,h⟩ := hp.odd_of_ne_two (by omega)
    dsimp [n]
    exact ⟨a+1,by omega⟩
  have pos := Nat.prime_two.factorization_pos_of_dvd hn even
  have wz : (2:ℕ) ≤ 2^n.factorization 2 :=
    (show 2^1 ≤ 2^n.factorization 2 from Nat.pow_le_pow_right (by decide) pos)
  have w3 : 1 ≤ 3^n.factorization 3 := Nat.one_le_pow _ _ (by decide)
  have bound : (∏ c ∈ F,c) ≤ N := by
    change p+1 = _ at split
    have le := Nat.mul_le_mul wz (Nat.mul_le_mul_right (∏ c ∈ F,c) w3)
    rw [one_mul, ← split] at le
    omega
  exact mem_raw hl hu hk pos (mem_products O F (fun c hc => (hF hc).1)
    (fun c hc => (primeF hc).pos) bound) split
end Search243

namespace Search243
open Finset
def Prefix (Q : Finset ℕ) (X : List ℕ) (N : ℕ) : Prop :=
  X.Nodup ∧ ∀ q, q ∈ X ↔ q ∈ Q ∧ q < N

structure Rules (Q : Finset ℕ) : Prop where
  start : Prefix Q [] 5
  prime : ∀ q ∈ Q, q.Prime
  clean : ∀ q ∈ Q, q ≠ 23 ∧ q ≠ 137 ∧ q ≠ 547

  excess : ∀ X N, Prefix Q X N → 128*num X < 243*X.prod
  deficit : ∀ X N, 4 ≤ N → Prefix Q X N → ¬ goodUpper X N
  scan : ∀ X N, 4≤N → Prefix Q X N → ∀ q∈Q, N≤q → q<2*N-1 → q ∈ raw N (budget X) (avail X)

theorem sound {Q : Finset ℕ} (R : Rules Q) (t : Cert) (X : List ℕ) (N : ℕ)
    (hN : 4≤N) (h : Prefix Q X N) (valid : check X N t = true) : False := by
  induction t generalizing X N with
  | cap => simp [check] at valid
  | «over» => exact (Nat.not_le.mpr (R.excess X N h)) (of_decide_eq_true valid)
  | «under» => exact R.deficit X N hN h (of_decide_eq_true valid)
  | jump M fs t ih =>
    obtain ⟨⟨hm,table⟩,go⟩ := (show (_ ∧ _) ∧ _ by simpa only [check,Bool.and_eq_true] using valid)
    obtain ⟨hl,hu⟩ := of_decide_eq_true hm
    apply ih X M (hN.trans hl) ⟨h.1,?_⟩ go
    intro p
    rw [h.2]
    constructor
    · exact fun ⟨hq,hp⟩ => ⟨hq,hp.trans_le hl⟩
    rintro ⟨hq,hp⟩
    refine ⟨hq,?_⟩
    by_contra! hn
    have hr := R.scan X N hN h p hq hn (hp.trans_le hu)
    have ht := List.all_eq_true.mp table p hr
    simp only [screen,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at ht
    obtain ⟨h23,h137,h547⟩ := R.clean p hq
    rcases ht with hbad | ⟨d,_,hd,hp',hm⟩
    · omega
    have hdvd := Nat.dvd_of_mod_eq_zero hm
    rcases (Nat.dvd_prime (R.prime p hq)).mp hdvd with rfl|rfl <;> omega
  | split a b ia ib =>
    obtain ⟨ha,hb⟩ := (show _ ∧ _ by simpa only [check,Bool.and_eq_true] using valid)
    by_cases hn : N ∈ Q
    · apply ia (N::X) (N+1) (by omega) ⟨List.nodup_cons.mpr ⟨fun hx => (Nat.lt_irrefl N) ((h.2 N).mp hx).2,h.1⟩,?_⟩ ha
      intro q
      simp only [List.mem_cons,h.2]
      constructor
      · rintro (rfl | ⟨hq,lt⟩)
        · exact ⟨hn,by omega⟩
        · exact ⟨hq,by omega⟩
      · rintro ⟨hq,lt⟩
        by_cases he : q=N
        · exact Or.inl he
        · exact Or.inr ⟨hq,by omega⟩
    · apply ib X (N+1) (by omega) ⟨h.1,?_⟩ hb
      intro q
      rw [h.2]
      constructor
      · rintro ⟨hq,lt⟩; exact ⟨hq,by omega⟩
      · rintro ⟨hq,lt⟩
        have : q≠N := fun e => hn (e ▸ hq)
        exact ⟨hq,by omega⟩
end Search243


namespace Search243
open Finset
theorem avail_nodup {X : List ℕ} (hn : X.Nodup) : (avail X).Nodup :=
  hn.filter _


end Search243

end

section

/- A uniform upper bound for the unseen factors, adapted from the merged Search243 proof of the seven-three component step. -/

open Finset

namespace OMA.ShiftTreeTail
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem bound (Q O : Finset ℕ) (N k : ℕ) (hN : 4 ≤ N)
    (hQ : ∀ p ∈ Q, p.Prime) (hge : ∀ p ∈ Q, N ≤ p)
    (hv : (∑ p ∈ Q, (p+1).factorization 3) ≤ k)
    (child : ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ p ∈ Q, c ∣ p+1 →
      (c ∈ Q ∨ c ∈ O) ∧ ∀ r ∈ Q, c ∣ r+1 → r=p) :
    (∏ p ∈ Q, (1+1/(p:ℚ))) ≤
      (((N:ℚ)+1)/((N:ℚ)-1))^(O.card+k) * (((N:ℚ)+1)/((N:ℚ)-3)) := by
  classical
  let B := fun q : ℕ => ((q:ℚ)+1)/((q:ℚ)-1)
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset ℕ)
  have props (q : ℕ) (h : g q ≠ 1) : (g q).Prime ∧ 5 ≤ g q := by
    obtain ⟨hp,h2,h3⟩ := (hg q).2.2.1 h
    have odd := hp.eq_two_or_odd.resolve_left h2
    have hz : g q ≠ 3 := fun hz => h3 (Finset.mem_singleton.mpr hz)
    have := hp.two_le
    exact ⟨hp,by omega⟩
  have memChild {q} (hq : q ∈ Q) (h : g q ≠ 1) :=
    child _ (props q h).1 (props q h).2 q hq (hg q).1
  have nontriv {q} (hm : g q ∈ Q) : g q ≠ 1 := (hQ _ hm).ne_one
  have small {q} (hq : q ∈ Q) (hm : g q ∈ Q) : 2*g q ≤ q+1 := by
    have hqr := hge q hq
    have hgr := hge _ hm
    exact two_mul_le (hQ _ hm) (by omega) (hQ q hq) (by omega) (hg q).1
  let L := Q.filter (fun q => g q ∉ Q)
  have lQ : L ⊆ Q := Finset.filter_subset _ _
  have hpath : (∏ q ∈ Q,(1+1/(q:ℚ))) ≤ ∏ q ∈ L,B q :=
    path_bound g B Q.card Q rfl (fun q hq => (hQ q hq).pos)
      (fun q hq hm => by have := small hq hm; have := (hQ _ hm).two_le; omega)
      (fun q hq r hr hm he => ((memChild hq (nontriv hm)).2 r hr (he ▸ (hg r).1)).symm)
      (fun q hq => one_add_le_B (hQ q hq).two_le)
      (fun q hq hm => B_step (hQ _ hm).two_le (small hq hm))
  let A := L.filter (fun q => g q ≠ 1)
  let C := L.filter (fun q => ¬g q ≠ 1)
  let D := C.filter (fun q => 3 ∣ q+1)
  let M := C.filter (fun q => ¬3 ∣ q+1)
  have aL : A ⊆ L := Finset.filter_subset _ _
  have cL : C ⊆ L := Finset.filter_subset _ _
  have dQ : D ⊆ Q := (Finset.filter_subset _ _).trans (cL.trans lQ)
  have mC : M ⊆ C := Finset.filter_subset _ _
  have haCard : A.card ≤ O.card := by
    apply Finset.card_le_card_of_injOn g
    · intro q hq
      have h := (memChild (lQ (aL hq)) (Finset.mem_filter.mp hq).2).1
      exact h.resolve_left (Finset.mem_filter.mp (aL hq)).2
    · intro q hq r hr he
      exact ((memChild (lQ (aL hq)) (Finset.mem_filter.mp hq).2).2 r (lQ (aL hr))
        (he ▸ (hg r).1)).symm
  have hdCard : D.card ≤ k := calc
    D.card = ∑ _ ∈ D, 1 := by simp
    _ ≤ ∑ q ∈ D, (q+1).factorization 3 := Finset.sum_le_sum fun q hq =>
      Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) (Finset.mem_filter.mp hq).2
    _ ≤ ∑ q ∈ Q, (q+1).factorization 3 := Finset.sum_le_sum_of_subset_of_nonneg dQ (by simp)
    _ ≤ k := hv
  have pow2 (q : ℕ) (hq : q ∈ M) : q+1 = 2^(q+1).primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero q)
    intro c hc hd
    by_contra h2
    have hg1 := not_not.mp (Finset.mem_filter.mp (mC hq)).2
    have e := Finset.mem_singleton.mp ((hg q).2.1 hg1 c hc h2 hd)
    exact (Finset.mem_filter.mp hq).2 (e ▸ hd)
  have hM : (∏ q ∈ M, B q) ≤ ((N:ℚ)+1)/((N:ℚ)-3) := by
    apply tail_bound _ _ _ rfl hN (fun q hq => hge q (lQ (cL (mC hq))))
    intro q hq r hr hlt
    have eq := pow2 q hq
    have er := pow2 r hr
    have hlt' : (q+1).primeFactorsList.length < (r+1).primeFactorsList.length := by
      by_contra! hle
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) hle
      omega
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hlt')
    rw [pow_succ] at h
    omega
  have ratN : (4:ℚ) ≤ N := by exact_mod_cast hN
  have b1 : 1 ≤ B N := by dsimp [B]; rw [le_div_iff₀ (by linarith)]; linarith
  have major (T : Finset ℕ) (hT : T ⊆ Q) (j : ℕ) (hj : T.card ≤ j) :
      (∏ q ∈ T, B q) ≤ B N ^ j := by
    refine le_trans ?_ (pow_le_pow_right₀ b1 hj)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => B_nonneg (hQ q (hT hq)).pos)
      (fun q hq => B_anti (by omega) (hge q (hT hq)))
  have hm0 : 0 ≤ ∏ q ∈ M, B q := Finset.prod_nonneg fun q hq => B_nonneg (hQ q (lQ (cL (mC hq)))).pos
  have hd0 : 0 ≤ ∏ q ∈ D, B q := Finset.prod_nonneg fun q hq => B_nonneg (hQ q (dQ hq)).pos
  apply hpath.trans
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => g q ≠ 1) B]
  change (∏ q ∈ A,B q) * (∏ q ∈ C,B q) ≤ B N ^ (O.card+k) * _
  rw [← Finset.prod_filter_mul_prod_filter_not C (fun q => 3 ∣ q+1) B]
  rw [pow_add,mul_assoc]
  exact mul_le_mul (major A (aL.trans lQ) _ haCard)
    (mul_le_mul (major D dQ _ hdCard) hM hm0 (pow_nonneg (by linarith : 0 ≤ B N) _))
    (mul_nonneg hd0 hm0) (pow_nonneg (by linarith : 0 ≤ B N) _)

end OMA.ShiftTreeTail

namespace OMA.ShiftTreeTail

/-- A unit-cost ordinary label in the global ledger can appear in at most one
successor; if it appears, it belongs to the finite support. -/
theorem ordinary_label {Q : Finset ℕ} {r : ℕ} (pr : r.Prime)
    (ledger : (∑ p ∈ Q, (p+1).factorization r) ≤ if r ∈ Q then 1 else 0) :
    (∀ p ∈ Q, r ∣ p+1 → r ∈ Q) ∧
    ∀ p ∈ Q, ∀ q ∈ Q, r ∣ p+1 → r ∣ q+1 → p=q := by
  classical
  have positive {p : ℕ} (dv : r ∣ p+1) : 1 ≤ (p+1).factorization r :=
    pr.factorization_pos_of_dvd (Nat.succ_ne_zero p) dv
  constructor
  · intro p hp dv
    by_contra miss
    rw [if_neg miss] at ledger
    have lower := Finset.single_le_sum (f := fun s : ℕ => (s+1).factorization r)
      (fun _ _ => Nat.zero_le _) hp
    have := positive dv
    omega
  · intro p hp q hq dp dq
    by_contra ne
    have sub : ({p,q} : Finset ℕ) ⊆ Q :=
      Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)
    have pair := Finset.sum_le_sum_of_subset_of_nonneg (f := fun s : ℕ => (s+1).factorization r)
      sub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne] at pair
    have lp := positive dp
    have lq := positive dq
    split at ledger <;> omega

/-- Bound the full abundance from a processed set X. The open ordinary labels O
may overapproximate the labels of X not used by any successor in X.
The global ternary cost is bounded by K and the processed cost is deducted. -/
theorem prefix_bound {Q X O : Finset ℕ} {N K : ℕ} (hN : 4 ≤ N)
    (pr : ∀ p ∈ Q, p.Prime) (sub : X ⊆ Q) (floor : ∀ p ∈ Q \ X, N ≤ p)
    (ternary : (∑ p ∈ Q, (p+1).factorization 3) ≤ K)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ p ∈ Q, (p+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (unused : ∀ r ∈ X, (∀ p ∈ X, ¬r ∣ p+1) → r ∈ O) :
    (∏ p ∈ Q, (1 + 1/(p:ℚ))) ≤ (∏ p ∈ X, (1 + 1/(p:ℚ))) *
      ((((N:ℚ)+1)/((N:ℚ)-1))^(O.card + (K - ∑ p ∈ X, (p+1).factorization 3)) *
        (((N:ℚ)+1)/((N:ℚ)-3))) := by
  classical
  have budget : (∑ p ∈ Q \ X, (p+1).factorization 3) ≤ K - ∑ p ∈ X, (p+1).factorization 3 := by
    have split := Finset.sum_sdiff (f := fun p : ℕ => (p+1).factorization 3) sub
    omega
  have cap := bound (Q \ X) O N _ hN (fun p hp => pr p (Finset.mem_sdiff.mp hp).1) floor budget
  have tail := cap (by
    intro c pc lo p hp dp
    obtain ⟨pq,px⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨inside,unique⟩ := ordinary_label pc (ledger c pc lo)
    constructor
    · by_cases inX : c ∈ X
      · right
        apply unused c inX
        intro s sx ds
        exact px ((unique s (sub sx) p pq ds dp) ▸ sx)
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨inside p pq dp, inX⟩)
    · intro s hs ds
      exact unique s (Finset.mem_sdiff.mp hs).1 p pq ds dp)
  rw [← Finset.prod_sdiff (f := fun p : ℕ => 1 + 1/(p:ℚ)) sub, mul_comm (∏ _ ∈ Q \ X, _)]
  exact mul_le_mul_of_nonneg_left tail (Finset.prod_nonneg fun _ _ => by positivity)

end OMA.ShiftTreeTail

end

section

/- Search semantics for the residual ordinary-prime and ternary budgets. -/
namespace Search243
open Finset

/-- The clipped cost in the search equals the true ternary valuation on a
prefix because the entire residual support has at most three factors of 3. -/
theorem prefix_cost_sum {Q : Finset ℕ} {X : List ℕ} (hn : X.Nodup) (hX : X.toFinset ⊆ Q)
    (ternary : ∑ q ∈ Q, (q+1).factorization 3 ≤ 3) :
    (X.map (fun q => cost (q+1))).sum = ∑ q ∈ X.toFinset, (q+1).factorization 3 := by
  rw [← List.sum_toFinset _ hn]
  apply Finset.sum_congr rfl
  intro q hq
  have hv : (q+1).factorization 3 ≤ 3 :=
    (Finset.single_le_sum (f := fun p : ℕ => (p+1).factorization 3)
      (fun _ _ => Nat.zero_le _) (hX hq)).trans ternary
  have d (i : ℕ) : (q+1) % (3^i) = 0 ↔ i ≤ (q+1).factorization 3 := by
    rw [← Nat.dvd_iff_mod_eq_zero,Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)]
  have d1 := d 1
  have d2 := d 2
  have d3 := d 3
  norm_num at d1 d2 d3
  unfold cost
  split_ifs <;> omega

theorem prefix_budget_le {Q : Finset ℕ} {X : List ℕ} (hn : X.Nodup) (hX : X.toFinset ⊆ Q)
    (ternary : ∑ q ∈ Q, (q+1).factorization 3 ≤ 3) :
    ∑ q ∈ Q \ X.toFinset, (q+1).factorization 3 ≤ budget X := by
  have total := Finset.sum_sdiff hX (f := fun q : ℕ => (q+1).factorization 3)
  rw [budget, prefix_cost_sum hn hX ternary]
  omega

theorem ledger_avail {X : List ℕ} {c : ℕ} (cx : c ∈ X.toFinset)
    (unused : ∀ r ∈ X.toFinset, ¬ c ∣ r+1) : c ∈ (avail X).toFinset := by
  apply List.mem_toFinset.mpr
  apply List.mem_filter.mpr
  refine ⟨List.mem_toFinset.mp cx, List.all_eq_true.mpr ?_⟩
  intro r hr
  exact bne_iff_ne.mpr fun h => unused r (List.mem_toFinset.mpr hr) (Nat.dvd_iff_mod_eq_zero.mpr h)

theorem ledger_frontier_child {Q : Finset ℕ} {X : List ℕ} (hX : X.toFinset ⊆ Q)
    (ledger : ∀ c : ℕ, c.Prime → 5 ≤ c →
      (∑ p ∈ Q, (p+1).factorization c) ≤ if c ∈ Q then 1 else 0)
    {c p : ℕ} (hc : c.Prime) (hc5 : 5 ≤ c) (hp : p ∈ Q \ X.toFinset) (hd : c ∣ p+1) :
    (c ∈ Q \ X.toFinset ∨ c ∈ (avail X).toFinset) ∧
      ∀ r ∈ Q \ X.toFinset, c ∣ r+1 → r=p := by
  have ⟨hpQ,hpX⟩ := mem_sdiff.mp hp
  obtain ⟨closed, one⟩ := OMA.ShiftTreeTail.ordinary_label hc (ledger c hc hc5)
  have cq := closed p hpQ hd
  have unique (r : ℕ) (hr : r ∈ Q) (dv : c ∣ r+1) : r = p := one r hr p hpQ dv hd
  refine ⟨?_,fun r hr dv => unique r (mem_sdiff.mp hr).1 dv⟩
  by_cases cx : c ∈ X.toFinset
  · exact Or.inr (ledger_avail cx fun r hr dv => hpX (unique r (hX hr) dv ▸ hr))
  · exact Or.inl (mem_sdiff.mpr ⟨cq,cx⟩)

theorem ledger_shape_factors {N p : ℕ} {Q : Finset ℕ} {X : List ℕ}
    (pr : ∀ q ∈ Q, q.Prime) (hpref : ∀ q, q ∈ X ↔ q ∈ Q ∧ q<N)
    (ledger : ∀ c : ℕ, c.Prime → 5 ≤ c →
      (∑ q ∈ Q, (q+1).factorization c) ≤ if c ∈ Q then 1 else 0)
    (hp : p ∈ Q) (hl : N≤p) (hu : p<2*N-1) (hN : 4≤N)
    (c : ℕ) (hc : c.Prime) (hc5 : 5≤c) (hd : c ∣ p+1) :
    c ∈ avail X ∧ (p+1).factorization c=1 := by
  have hX : X.toFinset ⊆ Q := fun q h => ((hpref q).mp (List.mem_toFinset.mp h)).1
  have pn : p ∈ Q \ X.toFinset :=
    mem_sdiff.mpr ⟨hp,fun h => hl.not_gt ((hpref p).mp (List.mem_toFinset.mp h)).2⟩
  have ⟨wherec,_⟩ := ledger_frontier_child hX ledger hc hc5 pn hd
  have nc : c < N := by
    have hodd := (pr p hp).eq_two_or_odd.resolve_left (by omega)
    have codd := hc.eq_two_or_odd.resolve_left (by omega)
    obtain ⟨t,ht⟩ := hd
    have ht2 : 2 ≤ t := by
      by_contra! lt
      interval_cases t <;> simp only [Nat.mul_zero,Nat.mul_one] at ht <;> omega
    have := Nat.mul_le_mul_left c ht2
    omega
  have ch : c ∈ avail X := by
    rcases wherec with outside | inside
    · obtain ⟨cq,miss⟩ := mem_sdiff.mp outside
      exact False.elim (miss (List.mem_toFinset.mpr ((hpref c).mpr ⟨cq,nc⟩)))
    · exact List.mem_toFinset.mp inside
  have hbal := ledger c hc hc5
  have hv := hc.factorization_pos_of_dvd (Nat.succ_ne_zero p) hd
  have hs : (p+1).factorization c ≤ ∑ q ∈ Q, (q+1).factorization c :=
    Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization c) (fun _ _ => Nat.zero_le _) hp
  have cap : (∑ q ∈ Q, (q+1).factorization c) ≤ 1 := by split at hbal <;> omega
  exact ⟨ch, le_antisymm (hs.trans cap) hv⟩

theorem ledger_scan {Q : Finset ℕ} (pr : ∀ q ∈ Q, q.Prime)
    (ternary : ∑ q ∈ Q, (q+1).factorization 3 ≤ 3)
    (ledger : ∀ c : ℕ, c.Prime → 5 ≤ c →
      (∑ q ∈ Q, (q+1).factorization c) ≤ if c ∈ Q then 1 else 0) :
    ∀ X N, 4≤N → Prefix Q X N → ∀ p∈Q, N≤p → p<2*N-1 → p ∈ raw N (budget X) (avail X) := by
  intro X N hN pref p hp hl hu
  have sub : X.toFinset ⊆ Q := fun q hq => ((pref.2 q).mp (List.mem_toFinset.mp hq)).1
  apply shape (pr p hp) hl hN hu
  · apply le_trans _ (prefix_budget_le pref.1 sub ternary)
    apply Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization 3) (fun _ _ => Nat.zero_le _)
    exact mem_sdiff.mpr ⟨hp,fun hh => hl.not_gt ((pref.2 p).mp (List.mem_toFinset.mp hh)).2⟩
  · exact ledger_shape_factors pr pref.2 ledger hp hl hu hN

end Search243

end

section

/- Factor a suffix root without an upper bound on its size. -/

namespace Search243
open Finset

/-- When the largest ordinary factor is in the processed prefix, every ordinary
factor is an available label. Each is used exactly once in this successor. -/
theorem suffix_root_shape {Q : Finset ℕ} {X : List ℕ} {N p : ℕ}
    (pr : ∀ q ∈ Q, q.Prime) (n4 : 4 ≤ N) (pref : Prefix Q X N)
    (hp : p ∈ Q \ X.toFinset)
    (ternary : (∑ q ∈ Q, (q+1).factorization 3) ≤ 3)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ q ∈ Q, (q+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (top : let F := (p+1).primeFactors.filter (fun r => 5 ≤ r)
      ∀ h : F.Nonempty, F.max' h ∈ (avail X).toFinset) :
    let n := p+1
    let F := n.primeFactors.filter (fun r => 5 ≤ r)
    F ⊆ (avail X).toFinset ∧ (∀ r ∈ F, n.factorization r = 1) ∧
    0 < n.factorization 2 ∧ n.factorization 3 ≤ budget X ∧
    n = 2^n.factorization 2 * (3^n.factorization 3 * (∏ r ∈ F, r)) := by
  classical
  let n := p+1
  let F := n.primeFactors.filter (fun r => 5 ≤ r)
  have sub : X.toFinset ⊆ Q := fun r hr => ((pref.2 r).mp (List.mem_toFinset.mp hr)).1
  obtain ⟨pq,px⟩ := mem_sdiff.mp hp
  have members {r : ℕ} (hr : r ∈ F) :
      r ∈ (avail X).toFinset ∧ n.factorization r = 1 := by
    obtain ⟨rf,r5⟩ := mem_filter.mp hr
    have prime := Nat.prime_of_mem_primeFactors rf
    have divides := Nat.dvd_of_mem_primeFactors rf
    have ne : F.Nonempty := ⟨r,hr⟩
    have max_in := (List.mem_filter.mp (List.mem_toFinset.mp (top ne))).1
    have rlt : r < N := (le_max' F r hr).trans_lt (((pref.2 _).mp max_in).2)
    have front := (ledger_frontier_child sub ledger prime r5 hp divides).1
    have available : r ∈ (avail X).toFinset := by
      rcases front with suffix | done
      · obtain ⟨rq,rx⟩ := mem_sdiff.mp suffix
        exact (rx (List.mem_toFinset.mpr ((pref.2 r).mpr ⟨rq,rlt⟩))).elim
      · exact done
    have htotal : (∑ q ∈ Q, (q+1).factorization r) ≤ 1 :=
      (ledger r prime r5).trans (by split <;> omega)
    have upper : n.factorization r ≤ 1 :=
      (Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization r)
        (fun _ _ => Nat.zero_le _) pq).trans htotal
    exact ⟨available, le_antisymm upper (prime.factorization_pos_of_dvd (Nat.succ_ne_zero p) divides)⟩
  have pN : N ≤ p := by
    by_contra! lo
    exact px (List.mem_toFinset.mpr ((pref.2 p).mpr ⟨pq,lo⟩))
  have even : 2 ∣ n := by
    obtain ⟨k,hk⟩ := (pr p pq).odd_of_ne_two (by omega)
    exact ⟨k+1,by dsimp [n]; omega⟩
  have positive := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) even
  have budget_bound : n.factorization 3 ≤ budget X :=
    (Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization 3)
      (fun _ _ => Nat.zero_le _) hp).trans (prefix_budget_le pref.1 sub ternary)
  refine ⟨fun _ hr => (members hr).1, fun _ hr => (members hr).2, positive, budget_bound, ?_⟩
  have cover : n.primeFactors ⊆ insert 2 (insert 3 F) := by
    intro c hc
    by_cases h2 : c = 2
    · simp [h2]
    by_cases h3 : c = 3
    · simp [h3]
    have pc := Nat.prime_of_mem_primeFactors hc
    have four : c ≠ 4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ pc)
    have c5 : 5 ≤ c := by have := pc.two_le; omega
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hc,c5⟩))
  have expand := Finset.prod_subset (f := fun c => c^n.factorization c) cover (by
    intro c _ outside
    have z : n.factorization c = 0 := by simpa [← Finsupp.notMem_support_iff] using outside
    simp [z])
  calc
    n = _ := (Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p)).trans expand
    _ = _ := by
      rw [Finset.prod_insert (by simp [F]), Finset.prod_insert (by simp [F])]
      congr 2
      exact Finset.prod_congr rfl fun r hr => by simp [(members hr).2]

end Search243

end

section

/- Lower bounds for the least suffix root having each ordinary, ternary, or Mersenne label. -/

namespace Search243.RootFloor

open Finset

/-- Keep the largest selected factor with each truncated subset product. -/
def tagged (cap : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => [(1, 0)]
  | r :: rs =>
    let ps := tagged cap rs
    ps ++ ((ps.map fun s => (r * s.1, max r s.2)).filter fun s => s.1 ≤ cap)

theorem tagged_mem {cap : ℕ} (O : List ℕ) (F : Finset ℕ)
    (sub : ∀ r ∈ F, r ∈ O) (pos : ∀ r ∈ F, 0 < r) (size : ∏ r ∈ F,r ≤ cap) :
    ((∏ r ∈ F,r), F.sup id) ∈ tagged cap O := by
  classical
  induction O generalizing F with
  | nil =>
    have h : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun r hr => by simpa using sub r hr
    simp [h, tagged]
  | cons r rs ih =>
    by_cases hr : r ∈ F
    · let G := F.erase r
      have hprod := Finset.mul_prod_erase F (fun t : ℕ => t) hr
      have hsup : max r (G.sup id) = F.sup id := by
        rw [← Finset.insert_erase hr]; simp [G]
      have ss : ∀ t ∈ G, t ∈ rs := fun t ht =>
        (List.mem_cons.mp (sub _ (mem_of_mem_erase ht))).resolve_left (ne_of_mem_erase ht)
      have sg : ∏ t ∈ G,t ≤ cap := (Nat.le_mul_of_pos_left _ (pos r hr)).trans
        (show r * (∏ t ∈ G,t) ≤ cap from hprod ▸ size)
      have mem := ih G ss (fun t ht => pos t (mem_of_mem_erase ht)) sg
      apply List.mem_append_right
      apply List.mem_filter.mpr ⟨?_, by simpa using size⟩
      exact List.mem_map.mpr ⟨_,mem,Prod.ext hprod hsup⟩
    · apply List.mem_append_left
      apply ih F _ pos size
      intro t ht
      exact (List.mem_cons.mp (sub t ht)).resolve_left (fun e => hr (e ▸ ht))

/-- Examine at most `fuel` successive powers of two in one shape. -/
def series (reject : ℕ → Bool) (N cap : ℕ) : ℕ → ℕ → ℕ
  | 0, s => min cap (max N (s-1))
  | f+1, s =>
    if cap ≤ s-1 then cap else
    if N ≤ s-1 ∧ reject (s-1) = false then s-1 else series reject N cap f (2*s)

theorem series_lo (reject : ℕ → Bool) {N cap : ℕ} (h : N ≤ cap) (fuel s : ℕ) :
    N ≤ series reject N cap fuel s := by
  induction fuel generalizing s with
  | zero => simp [series,h]
  | succ f ih =>
    simp only [series]
    split
    · exact h
    · split
      · rename_i a; exact a.1
      · exact ih _

theorem series_sound {reject : ℕ → Bool} {N cap p : ℕ} (hp : N ≤ p) (ok : reject p = false)
    (fuel s d : ℕ) (he : p+1 = 2^d*s) : series reject N cap fuel s ≤ p := by
  have hs : s-1 ≤ p := by
    have t := Nat.le_mul_of_pos_left s (by positivity : 0 < 2^d)
    omega
  induction fuel generalizing s d with
  | zero => exact (min_le_right _ _).trans (max_le hp hs)
  | succ f ih =>
    simp only [series]
    split
    · omega
    split
    · exact hs
    · rename_i hn
      cases d with
      | zero => simp only [pow_zero, one_mul] at he; exact (hn (by simpa [←he] using And.intro hp ok)).elim
      | succ d =>
        have e : p+1 = 2^d*(2*s) := by rw [he,pow_succ]; ring
        have big := Nat.le_mul_of_pos_left (2*s) (by positivity : 0 < 2^d)
        exact ih (2*s) d e (by omega)

def baseFloor (reject : ℕ → Bool) (N cap fuel u : ℕ) : ℕ :=
  let v := 2*u
  let l := ((N+1)/v).log2
  series reject N cap fuel (2^l*v)

theorem baseFloor_sound {reject : ℕ → Bool} {N cap p a u : ℕ} (fuel : ℕ)
    (hp : N ≤ p) (ok : reject p = false) (ha : 0 < a) (he : p+1 = 2^a*u) :
    baseFloor reject N cap fuel u ≤ p := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have hu : 0 < 2*u := by
    by_contra! h
    have hu : u=0 := by omega
    simp [hu] at he
  have eq : p+1 = 2^d*(2*u) := by rw [he,pow_succ]; ring
  let l := ((N+1)/(2*u)).log2
  have divle : (N+1)/(2*u) ≤ 2^d := by
    have := Nat.div_le_div_right (c:=2*u) (show N+1 ≤ p+1 by omega)
    simpa [eq,Nat.mul_div_cancel _ hu] using this
  have hh : l ≤ d := by
    by_cases h : (N+1)/(2*u) = 0
    · simp [l,h]
    have hl := (Nat.log2_lt h).mpr (show (N+1)/(2*u) < 2^(d+1) by
      rw [pow_succ]
      have p2 : 0<2^d := by positivity
      omega)
    change ((N+1)/(2*u)).log2 ≤ d
    omega
  apply series_sound hp ok fuel _ (d-l)
  change p+1 = 2^(d-l)*(2^l*(2*u))
  calc p+1 = 2^d*(2*u) := eq
       _ = 2^(d-l)*(2^l*(2*u)) := by
         have e : (2:ℕ)^d = 2^(d-l)*2^l := by rw [← pow_add, Nat.sub_add_cancel hh]
         exact (congrArg (· * (2*u)) e).trans (mul_assoc ..)

def label (t j : ℕ) : ℕ := if t=0 ∧ j≠0 then 3 else t

/-- Each row gives a valid lower bound for its own shape, classified by its largest ordinary label. -/
def table (reject : ℕ → Bool) (N cap fuel : ℕ) (O : List ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  (tagged cap O).flatMap fun zu => (List.range (k+1)).map fun j =>
    (label zu.2 j, baseFloor reject N cap fuel (3^j*zu.1))

def lookup (cap tag : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => cap
  | s :: ss => if s.1 = tag then min s.2 (lookup cap tag ss) else lookup cap tag ss

theorem lookup_le_cap (cap tag : ℕ) (rows : List (ℕ × ℕ)) : lookup cap tag rows ≤ cap := by
  induction rows with
  | nil => rfl
  | cons s ss ih => simp only [lookup]; split <;> [exact (min_le_right _ _).trans ih; exact ih]

theorem lookup_le_of_mem {cap tag b : ℕ} {rows : List (ℕ × ℕ)} (h : (tag,b) ∈ rows) : lookup cap tag rows ≤ b := by
  induction rows with
  | nil => simp at h
  | cons s ss ih =>
    rcases List.mem_cons.mp h with h|h
    · subst s; simp [lookup]
    · simp only [lookup]; split <;> [exact (min_le_right _ _).trans (ih h); exact ih h]

theorem root_floor {reject : ℕ → Bool} {N cap fuel p a j k : ℕ} {O : List ℕ} (F : Finset ℕ)
    (hp : N ≤ p) (ok : reject p = false) (sub : ∀ r ∈ F, r ∈ O) (pos : ∀ r ∈ F, 0 < r)
    (ha : 0 < a) (hj : j ≤ k) (he : p+1 = 2^a*(3^j*(∏ r ∈ F,r))) :
    lookup cap (label (F.sup id) j) (table reject N cap fuel O k) ≤ p := by
  by_cases hcap : cap ≤ p
  · exact (lookup_le_cap ..).trans hcap
  have size : ∏ r ∈ F,r ≤ cap := by
    have h : (∏ r ∈ F,r) ≤ 2^a*(3^j*(∏ r ∈ F,r)) :=
      (Nat.le_mul_of_pos_left _ (by positivity : 0<3^j)).trans
        (Nat.le_mul_of_pos_left _ (by positivity : 0<2^a))
    omega
  have hm : (label (F.sup id) j, baseFloor reject N cap fuel (3^j*(∏ r ∈ F,r))) ∈
      table reject N cap fuel O k := by
    unfold table
    apply List.mem_flatMap.mpr
    refine ⟨_,tagged_mem O F sub pos size, ?_⟩
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr (show j < k+1 by omega), rfl⟩
  exact (lookup_le_of_mem hm).trans (baseFloor_sound fuel hp ok ha he)

theorem floor_lo {reject : ℕ → Bool} {N cap fuel k tag : ℕ} (O : List ℕ) (hc : N ≤ cap) :
    N ≤ lookup cap tag (table reject N cap fuel O k) := by
  have all : ∀ r ∈ table reject N cap fuel O k, N ≤ r.2 := by
    intro r hr
    obtain ⟨zu,_,hm⟩ := List.mem_flatMap.mp hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    exact series_lo _ hc _ _
  generalize table reject N cap fuel O k = rows at *
  induction rows with
  | nil => exact hc
  | cons r rs ih =>
    have it := ih (fun s hs => all s (List.mem_cons_of_mem _ hs))
    simp only [lookup]; split <;> [exact le_min (all r List.mem_cons_self) it; exact it]

theorem label_eq {F : Finset ℕ} (pos : ∀ r ∈ F, 0 < r) (j : ℕ) :
    label (F.sup id) j = if h : F.Nonempty then F.max' h else if j=0 then 0 else 3 := by
  classical
  by_cases h : F.Nonempty
  · have he : F.sup id = F.max' h := (Finset.sup'_eq_sup h id).symm
    have hn : F.max' h ≠ 0 := (pos _ (F.max'_mem h)).ne'
    simp [h,he,hn,label]
  · have he := Finset.not_nonempty_iff_eq_empty.mp h
    by_cases hj : j=0 <;> simp [he,hj,label]

/-- The complete certificate interface for a suffix root whose largest ordinary factor is available. -/
theorem suffix_floor {Q : Finset ℕ} {X : List ℕ} {N cap fuel p : ℕ} {reject : ℕ → Bool}
    (pr : ∀ q ∈ Q, q.Prime) (n4 : 4 ≤ N) (pref : Prefix Q X N)
    (hp : p ∈ Q \ X.toFinset) (ok : reject p = false)
    (ternary : (∑ q ∈ Q, (q+1).factorization 3) ≤ 3)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ q ∈ Q, (q+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (top : let F := (p+1).primeFactors.filter (fun r => 5 ≤ r)
      ∀ h : F.Nonempty, F.max' h ∈ (avail X).toFinset) :
    let F := (p+1).primeFactors.filter (fun r => 5 ≤ r)
    let t := if h : F.Nonempty then F.max' h else if (p+1).factorization 3=0 then 0 else 3
    lookup cap t (table reject N cap fuel (avail X) (budget X)) ≤ p := by
  classical
  let F := (p+1).primeFactors.filter (fun r => 5 ≤ r)
  have pos : ∀ r ∈ F, 0 < r := fun r hr => Nat.lt_of_lt_of_le (by decide : 0 < 5) (mem_filter.mp hr).2
  have hpN : N ≤ p := by
    by_contra! lt
    obtain ⟨pq,px⟩ := mem_sdiff.mp hp
    exact px (List.mem_toFinset.mpr ((pref.2 _).mpr ⟨pq,lt⟩))
  obtain ⟨sub,_,ha,hj,he⟩ := suffix_root_shape pr n4 pref hp ternary ledger top
  change lookup cap (if h : F.Nonempty then F.max' h else if (p+1).factorization 3=0 then 0 else 3)
    (table reject N cap fuel (avail X) (budget X)) ≤ p
  rw [←label_eq pos]
  exact root_floor F hpN ok (fun r hr => List.mem_toFinset.mp (sub hr)) pos ha hj he

end Search243.RootFloor

end

section

namespace OMA.TailGap

/-- A necessary integer inequality for the priorWeight numerator A and denominator B. -/
theorem integer_tail {A B H N c : ℕ} {total : ℚ}
    (hB : 0 < B) (hH : 1 < H) (hN : 4 ≤ N)
    (lower : (243 / 128 : ℚ) * (1 - 1 / (H : ℚ)) ≤ total)
    (upper : total ≤ (A : ℚ) / B * (((N : ℚ) + 1) / (N - 1)) ^ c *
      (((N : ℚ) + 1) / (N - 3))) :
    243 * (H-1) * B * (N-1)^c * (N-3) ≤ 128 * H * A * (N+1)^(c+1) := by
  have Hpos : 0 < (H : ℚ) := by exact_mod_cast (show 0 < H by omega)
  have Bpos : 0 < (B : ℚ) := by exact_mod_cast hB
  have Ng : (4 : ℚ) ≤ N := by exact_mod_cast hN
  have N1pos : 0 < (N : ℚ) - 1 := by linarith
  have N3pos : 0 < (N : ℚ) - 3 := by linarith
  have low :
      (243 / 128 : ℚ) * (1 - 1 / (H : ℚ)) = 243 * (H - 1 : ℚ) / (128 * H) := by
    field_simp
  have high :
      (A : ℚ) / B * (((N : ℚ) + 1) / (N - 1)) ^ c * (((N : ℚ) + 1) / (N - 3)) =
      ((A : ℚ) * (N + 1 : ℚ) ^ (c+1)) / ((B : ℚ) * (N - 1 : ℚ)^c * (N - 3 : ℚ)) := by
    simp only [div_pow, div_mul_div_comm, pow_succ, mul_assoc]
  have bound := lower.trans upper
  rw [low, high] at bound
  have cross := (div_le_div_iff₀ (by positivity) (by positivity)).mp bound
  have Q : 243 * (H - 1 : ℚ) * B * (N - 1 : ℚ)^c * (N - 3 : ℚ) ≤
      128 * H * (A : ℚ) * (N+1 : ℚ)^(c+1) := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using cross
  have H1 : 1 ≤ H := by omega
  have N1 : 1 ≤ N := by omega
  have N3 : 3 ≤ N := by omega
  exact_mod_cast Q

/-- A priorWeight of weight A/B cannot already reach the strict upper bound. -/
theorem integer_prefix {A B : ℕ} {total : ℚ} (hB : 0 < B)
    (weight_le : (A : ℚ) / B ≤ total) (upper : total < 243 / 128) :
    128 * A < 243 * B := by
  have pos : 0 < (B : ℚ) := by exact_mod_cast hB
  have cross := (div_lt_div_iff₀ pos (by norm_num : (0 : ℚ) < 128)).mp (weight_le.trans_lt upper)
  exact_mod_cast (show 128 * (A : ℚ) < 243 * B by linarith)

end OMA.TailGap

end

section

/- Soundness hypotheses for the residual 243/128 search after erasing one large terminal. -/

namespace Search243
open Finset

private theorem weight_form (X : Finset ℕ) (pos : ∀ p ∈ X, 0 < p) :
    (∏ p ∈ X, (1 + 1/(p:ℚ))) = ∏ p ∈ X, (((p:ℚ)+1)/p) := by
  apply prod_congr rfl
  intro p hp
  have hp' : (0:ℚ) < p := by exact_mod_cast pos p hp
  field_simp

private theorem prefix_value {X : List ℕ} (nodup : X.Nodup)
    (pos : ∀ p ∈ X.toFinset, 0 < p) :
    (∏ p ∈ X.toFinset, (1+1/(p:ℚ))) = (num X:ℚ)/X.prod := by
  rw [weight_form _ pos, Finset.prod_div_distrib]
  have numerator : (∏ p ∈ X.toFinset, (p+1)) = num X := List.prod_toFinset _ nodup
  have denominator : (∏ p ∈ X.toFinset, p) = X.prod := by
    simpa using List.prod_toFinset (fun p : ℕ => p) nodup
  have numQ := congrArg (Nat.cast : ℕ → ℚ) numerator
  simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_one] at numQ
  have denQ := congrArg (Nat.cast : ℕ → ℚ) denominator
  simp only [Nat.cast_prod] at denQ
  rw [numQ, denQ]

/-- The checker requires only an ordinary-label ledger, at most three ternary
charges, the allowed-prime restrictions and a two-sided abundance interval. -/
theorem residual_rules {Q : Finset ℕ}
    (allowed : ∀ p ∈ Q, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ))
    (ternary : (∑ p ∈ Q, (p+1).factorization 3) ≤ 3)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ p ∈ Q, (p+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (lower : (243/128 : ℚ)*((2^64:ℚ)/(2^64+1)) ≤ ∏ p ∈ Q, (((p:ℚ)+1)/p))
    (upper : (∏ p ∈ Q, (((p:ℚ)+1)/p)) < 243/128) : Rules Q := by
  classical
  have prime (p) (hp : p ∈ Q) := (allowed p hp).1
  have locus {X N} (pref : Prefix Q X N) : X.toFinset ⊆ Q :=
    fun p hp => ((pref.2 p).mp (List.mem_toFinset.mp hp)).1
  have full := weight_form Q (fun p hp => (prime p hp).pos)
  have dpos {X N} (pref : Prefix Q X N) : 0 < X.prod := by
    apply List.prod_pos
    intro p hp
    exact (prime _ ((pref.2 p).mp hp).1).pos
  refine ⟨?_,prime,?_,?_,?_,ledger_scan prime ternary ledger⟩
  · refine ⟨List.nodup_nil,?_⟩
    intro p
    simp only [List.not_mem_nil, false_iff, not_and]
    intro hp
    have lo := (allowed p hp).2.1
    have ne : p ≠ 4 := fun e => by subst p; exact (by decide : ¬Nat.Prime 4) (prime _ hp)
    omega
  · intro p hp
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using (allowed p hp).2.2
  · intro X N pref
    apply OMA.TailGap.integer_prefix (dpos pref) _ upper
    rw [← full, ← prefix_value pref.1 (fun p hp => (prime p (locus pref hp)).pos)]
    exact Finset.prod_le_prod_of_subset_of_one_le (locus pref)
      (fun _ _ => by positivity) (fun _ _ _ => le_add_of_nonneg_right (by positivity))
  · intro X N n4 pref
    have lo : ∀ p ∈ Q \ X.toFinset, N ≤ p := by
      intro p hp
      obtain ⟨pq,px⟩ := mem_sdiff.mp hp
      by_contra! lt
      exact px (List.mem_toFinset.mpr ((pref.2 p).mpr ⟨pq,lt⟩))
    have cap := OMA.ShiftTreeTail.prefix_bound (O := (avail X).toFinset)
      n4 prime (locus pref) lo ternary ledger (fun _ cx free => ledger_avail cx free)
    rw [full, prefix_value pref.1 (fun p hp => (prime p (locus pref hp)).pos),
      List.toFinset_card_of_nodup (avail_nodup pref.1), ← prefix_cost_sum pref.1 (locus pref) ternary] at cap
    have lo' : (243/128 : ℚ) * (1-1/((2^64+1 : ℕ):ℚ)) ≤ ∏ p ∈ Q, (((p:ℚ)+1)/p) := by
      norm_num at lower ⊢
      exact lower
    have cross := OMA.TailGap.integer_tail (A := num X) (B := X.prod) (H := 2^64+1)
      (c := (avail X).length+budget X) (dpos pref) (by decide) n4 lo'
      (by simpa only [budget, mul_assoc] using cap)
    exact fun h => (Nat.not_lt_of_ge (by simpa using cross)) h

end Search243

end

section

/- Integer comparison for a product of separately bounded height-one chain tails. -/

namespace Search243
open Finset

def tailNumer (v : List ℕ) (u m k : ℕ) : ℕ :=
  (v.map (·+1)).prod * (u+1)^k * (m+1)

def tailDenom (v : List ℕ) (u m k : ℕ) : ℕ :=
  (v.map (·-1)).prod * (u-1)^k * (m-3)

def floorDeficit (X : List ℕ) (lo : ℕ → ℕ) : Bool :=
  let v := (avail X).map lo
  let u := lo 3
  let m := lo 0
  decide (128*(2^64+1)*num X*tailNumer v u m (budget X) <
    243*2^64*X.prod*tailDenom v u m (budget X))

private theorem tailFraction (O : List ℕ) (lo : ℕ → ℕ) (k : ℕ)
    (hn : O.Nodup) (lc : ∀ t, 4 ≤ lo t) :
    ((∏ r ∈ O.toFinset, (((lo r:ℕ):ℚ)+1)/(((lo r:ℕ):ℚ)-1)) *
      ((((lo 3:ℕ):ℚ)+1)/(((lo 3:ℕ):ℚ)-1))^k * (((lo 0:ℕ):ℚ)+1)) /
      (((lo 0:ℕ):ℚ)-3) =
    (tailNumer (O.map lo) (lo 3) (lo 0) k : ℚ) /
      (tailDenom (O.map lo) (lo 3) (lo 0) k : ℚ) := by
  have one t : 1 ≤ lo t := by have := lc t; omega
  have three : 3 ≤ lo 0 := by have := lc 0; omega
  have pn : (∏ r ∈ O.toFinset, (((lo r:ℕ):ℚ)+1)) = (((O.map lo).map (·+1)).prod : ℕ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (List.prod_toFinset (fun r => lo r + 1) hn)
    simpa only [Nat.cast_prod,Nat.cast_add,Nat.cast_one,List.map_map,Function.comp_def] using h
  have pd : (∏ r ∈ O.toFinset, (((lo r:ℕ):ℚ)-1)) = (((O.map lo).map (·-1)).prod : ℕ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (List.prod_toFinset (fun r => lo r - 1) hn)
    simpa only [Nat.cast_prod,Nat.cast_sub (one _),Nat.cast_one,List.map_map,Function.comp_def] using h
  rw [Finset.prod_div_distrib,pn,pd]
  simp only [tailNumer,tailDenom,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub (one _), Nat.cast_sub three,Nat.cast_ofNat,div_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ac_rfl

private theorem prefixWeight {X : List ℕ} (hn : X.Nodup) (pos : ∀ p ∈ X.toFinset, 0 < p) :
    (∏ p ∈ X.toFinset, (1+1/(p:ℚ))) = (num X:ℚ)/X.prod := by
  have eq : (∏ p ∈ X.toFinset, (1+1/(p:ℚ))) = ∏ p ∈ X.toFinset, (((p:ℚ)+1)/p) := by
    apply prod_congr rfl
    intro p hp
    have pp : (0:ℚ)<p := by exact_mod_cast pos p hp
    field_simp
  rw [eq,Finset.prod_div_distrib]
  have pn : (∏ p ∈ X.toFinset, (p+1)) = num X := List.prod_toFinset _ hn
  have pd : (∏ p ∈ X.toFinset, p) = X.prod := by simpa using List.prod_toFinset id hn
  have cn := congrArg (Nat.cast : ℕ → ℚ) pn
  have cd := congrArg (Nat.cast : ℕ → ℚ) pd
  simp only [Nat.cast_prod,Nat.cast_add,Nat.cast_one] at cn cd
  rw [cn,cd]

theorem floorDeficit_false {Q : Finset ℕ} {X : List ℕ} {N : ℕ}
    (pr : ∀ q ∈ Q, q.Prime) (pref : Prefix Q X N) (lo : ℕ → ℕ) (lc : ∀ t, 4 ≤ lo t)
    (lower : (243/128 : ℚ)*((2^64:ℚ)/(2^64+1)) ≤ ∏ p ∈ Q, (((p:ℚ)+1)/p))
    (tail : (∏ p ∈ Q \ X.toFinset, (1+1/(p:ℚ))) ≤
      (∏ r ∈ (avail X).toFinset, (((lo r:ℕ):ℚ)+1)/(((lo r:ℕ):ℚ)-1)) *
      ((((lo 3:ℕ):ℚ)+1)/(((lo 3:ℕ):ℚ)-1))^(budget X) * (((lo 0:ℕ):ℚ)+1)/(((lo 0:ℕ):ℚ)-3)) :
    floorDeficit X lo = false := by
  classical
  have sub : X.toFinset ⊆ Q := fun p hp => ((pref.2 p).mp (List.mem_toFinset.mp hp)).1
  have prodPos : 0 < X.prod := List.prod_pos fun p hp => (pr p ((pref.2 p).mp hp).1).pos
  have crossQ : (∏ q ∈ Q, (((q:ℚ)+1)/q)) = ∏ q ∈ Q, (1+1/(q:ℚ)) := by
    apply prod_congr rfl
    intro q hq
    have qp : (0:ℚ)<q := by exact_mod_cast (pr q hq).pos
    field_simp
  rw [crossQ, ← Finset.prod_sdiff (f:=fun p : ℕ => 1+1/(p:ℚ)) sub,
    prefixWeight pref.1 (fun p hp => (pr p (sub hp)).pos)] at lower
  rw [tailFraction (avail X) lo _ (avail_nodup pref.1) lc] at tail
  let v := (avail X).map lo
  let A := tailNumer v (lo 3) (lo 0) (budget X)
  let D := tailDenom v (lo 3) (lo 0) (budget X)
  have denPos : 0 < D := by
    have p : 0 < (v.map (·-1)).prod := by
      apply List.prod_pos
      intro i hi
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
      have := lc t
      omega
    have h3 := lc 3; have h0 := lc 0
    exact Nat.mul_pos (Nat.mul_pos p (pow_pos (by omega : 0 < lo 3-1) _)) (by omega)
  have bound : (243/128 : ℚ)*((2^64:ℚ)/(2^64+1)) ≤ ((A:ℚ)/D)*((num X:ℚ)/X.prod) :=
    lower.trans (mul_le_mul_of_nonneg_right tail (by positivity))
  have lc' : (243/128 : ℚ)*((2^64:ℚ)/(2^64+1)) = (243*2^64)/(128*(2^64+1)) := by norm_num
  rw [lc',div_mul_div_comm] at bound
  have dp : (0:ℚ) < D := by exact_mod_cast denPos
  have xp : (0:ℚ) < X.prod := by exact_mod_cast prodPos
  have c := (div_le_div_iff₀ (by positivity) (by positivity)).mp bound
  have c' : 243*2^64*X.prod*D ≤ 128*(2^64+1)*num X*A := by
    exact_mod_cast (show 243*2^64*(X.prod:ℚ)*D ≤ 128*(2^64+1)*(num X:ℚ)*A by
      simpa only [mul_assoc,mul_comm,mul_left_comm] using c)
  simpa [floorDeficit,A,D,v] using not_lt.mpr c'

end Search243

end

section

/- A necessary lower bound on every prime beyond a processed Search243 prefix. -/

open Finset

namespace Search243

/-- Any next prime must leave the new prefix below the strict abundance threshold. -/
def metricFloor (X : List ℕ) (N : ℕ) : ℕ :=
  max N (128*num X/(243*X.prod-128*num X)+1)

theorem prefix_metric {Q : Finset ℕ} (R : Rules Q) {X : List ℕ} {N : ℕ}
    (h : Prefix Q X N) : Prefix Q X (metricFloor X N) := by
  classical
  refine ⟨h.1, fun p => ?_⟩
  rw [h.2 p]
  constructor
  · exact fun ⟨hp,lt⟩ => ⟨hp,lt.trans_le (Nat.le_max_left ..)⟩
  rintro ⟨hp,lt⟩
  refine ⟨hp,?_⟩
  by_contra! hn
  let S := Q.filter (N ≤ ·)
  have pm : p ∈ S := mem_filter.mpr ⟨hp,hn⟩
  let m := S.min' ⟨p,pm⟩
  have hm : m ∈ S := S.min'_mem _
  have mq := (mem_filter.mp hm).1
  have nm := (mem_filter.mp hm).2
  have mp : m ≤ p := S.min'_le p pm
  have hmin {q} (hq : q ∈ Q) (nq : N ≤ q) : m ≤ q :=
    S.min'_le q (mem_filter.mpr ⟨hq,nq⟩)
  have add : Prefix Q (m::X) (m+1) := by
    refine ⟨List.nodup_cons.mpr ⟨fun hx => (not_lt_of_ge nm) ((h.2 m).mp hx).2,h.1⟩,?_⟩
    intro q
    simp only [List.mem_cons,h.2]
    constructor
    · rintro (rfl|⟨hq,qn⟩)
      · exact ⟨mq,by omega⟩
      · exact ⟨hq,by omega⟩
    · rintro ⟨hq,qm⟩
      by_cases qn : q<N
      · exact Or.inr ⟨hq,qn⟩
      · exact Or.inl (by have := hmin hq (by omega); omega)
  have hit := R.excess _ _ add
  simp only [num,List.map_cons,List.prod_cons] at hit
  have gap := R.excess _ _ h
  have le := Nat.sub_add_cancel gap.le
  have ub : 128*num X < (243*X.prod - 128*num X)*m := by
    change 128*((m+1)*num X) < 243*(m*X.prod) at hit
    nlinarith only [hit,congrArg (fun t : ℕ => t*m) le]
  have div : 128*num X/(243*X.prod - 128*num X) < m :=
    (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt gap)).mpr (by simpa [Nat.mul_comm] using ub)
  change p < max N _ at lt
  omega

end Search243

end

section

/- The checker skips a gap only after inspecting every candidate supplied by the scan rule.
Fuel exhaustion leaves the branch unverified. -/

namespace Search243

def firstAllowed (reject : ℕ → Bool) (N : ℕ) : ℕ → List ℕ → ℕ
  | stop, [] => stop
  | stop, p :: ps =>
    if N ≤ p ∧ p < stop ∧ reject p = false then firstAllowed reject N p ps
    else firstAllowed reject N stop ps

theorem firstAllowed_le_stop (reject : ℕ → Bool) (N stop : ℕ) (ps : List ℕ) :
    firstAllowed reject N stop ps ≤ stop := by
  induction ps generalizing stop with
  | nil => exact le_rfl
  | cons p ps ih =>
    simp only [firstAllowed]
    split
    · rename_i hp
      exact (ih p).trans hp.2.1.le
    · exact ih stop

theorem firstAllowed_bounds (reject : ℕ → Bool) {N stop : ℕ} (h : N ≤ stop)
    (ps : List ℕ) : N ≤ firstAllowed reject N stop ps ∧ firstAllowed reject N stop ps ≤ stop := by
  induction ps generalizing stop with
  | nil => exact ⟨h, le_rfl⟩
  | cons p ps ih =>
    simp only [firstAllowed]
    split
    · rename_i hp
      have b := ih hp.1
      exact ⟨b.1, b.2.trans hp.2.1.le⟩
    · exact ih h

theorem firstAllowed_le {reject : ℕ → Bool} {N stop p : ℕ} {ps : List ℕ}
    (hp : p ∈ ps) (hn : N ≤ p) (hr : reject p = false) : firstAllowed reject N stop ps ≤ p := by
  induction ps generalizing stop with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | hq
    · simp only [firstAllowed]
      by_cases lt : p < stop
      · rw [if_pos ⟨hn, lt, hr⟩]
        exact (firstAllowed_bounds reject hn qs).2
      · rw [if_neg (fun e => lt e.2.1)]
        exact (firstAllowed_le_stop reject N stop qs).trans (by omega)
    · simp only [firstAllowed]
      split <;> exact ih hq

def nextAllowed (reject : ℕ → Bool) (X : List ℕ) (N : ℕ) : ℕ :=
  firstAllowed reject N (2*N-1) (raw N (budget X) (avail X))

theorem prefix_jump {Q : Finset ℕ} (R : Rules Q) {reject : ℕ → Bool}
    (hr : ∀ p ∈ Q, reject p = false) {N : ℕ} {X : List ℕ}
    (hN : 4 ≤ N) (h : Prefix Q X N) : Prefix Q X (nextAllowed reject X N) := by
  have b := firstAllowed_bounds reject (N := N) (stop := 2*N-1) (by omega)
    (raw N (budget X) (avail X))
  change N ≤ nextAllowed reject X N ∧ nextAllowed reject X N ≤ 2*N-1 at b
  refine ⟨h.1, fun p => ?_⟩
  rw [h.2]
  constructor
  · exact fun ⟨hq, hp⟩ => ⟨hq, hp.trans_le b.1⟩
  rintro ⟨hq, hp⟩
  refine ⟨hq, ?_⟩
  by_contra! hn
  have hm := R.scan X N hN h p hq hn (hp.trans_le b.2)
  exact (not_le_of_gt hp) (firstAllowed_le hm hn (hr p hq))

theorem prefix_include {Q : Finset ℕ} {N : ℕ} {X : List ℕ}
    (h : Prefix Q X N) (hn : N ∈ Q) : Prefix Q (N::X) (N+1) := by
  refine ⟨List.nodup_cons.mpr ⟨fun hx => (Nat.lt_irrefl N) ((h.2 N).mp hx).2, h.1⟩, ?_⟩
  intro q
  simp only [List.mem_cons, h.2]
  constructor
  · rintro (rfl | ⟨hq, lt⟩)
    · exact ⟨hn, by omega⟩
    · exact ⟨hq, by omega⟩
  · rintro ⟨hq, lt⟩
    by_cases he : q=N
    · exact Or.inl he
    · exact Or.inr ⟨hq, by omega⟩

theorem prefix_exclude {Q : Finset ℕ} {N : ℕ} {X : List ℕ}
    (h : Prefix Q X N) (hn : N ∉ Q) : Prefix Q X (N+1) := by
  refine ⟨h.1, ?_⟩
  intro q
  rw [h.2]
  constructor
  · rintro ⟨hq, lt⟩
    exact ⟨hq, by omega⟩
  · rintro ⟨hq, lt⟩
    have : q ≠ N := fun e => hn (e ▸ hq)
    exact ⟨hq, by omega⟩

def autoCheck (reject : ℕ → Bool) : ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, X, N =>
    if 243*X.prod ≤ 128*num X then true else
    if goodUpper X N then true else
    let M := nextAllowed reject X N
    if M=N then autoCheck reject f (N::X) (N+1) && autoCheck reject f X (N+1)
    else autoCheck reject f X M

theorem autoSound {Q : Finset ℕ} (R : Rules Q) {reject : ℕ → Bool}
    (hr : ∀ p ∈ Q, reject p = false) (fuel : ℕ) (X : List ℕ) (N : ℕ)
    (hN : 4 ≤ N) (h : Prefix Q X N) (v : autoCheck reject fuel X N = true) : False := by
  induction fuel generalizing X N with
  | zero => simp [autoCheck] at v
  | succ f ih =>
    simp only [autoCheck] at v
    split at v
    · rename_i hh
      exact (Nat.not_le.mpr (R.excess X N h)) hh
    split at v
    · rename_i hh
      exact R.deficit X N hN h hh
    split at v
    · obtain ⟨ha, hb⟩ := (show _ ∧ _ by simpa only [Bool.and_eq_true] using v)
      by_cases hn : N ∈ Q
      · exact ih (N::X) (N+1) (by omega) (prefix_include h hn) ha
      · exact ih X (N+1) (by omega) (prefix_exclude h hn) hb
    · have b := firstAllowed_bounds reject (N := N) (stop := 2*N-1) (by omega)
          (raw N (budget X) (avail X))
      exact ih X _ (hN.trans b.1) (prefix_jump R hr hN h) v

def NoPrefix (reject : ℕ → Bool) (X : List ℕ) (N : ℕ) : Prop :=
  ∀ (Q : Finset ℕ) (_ : Rules Q), (∀ p ∈ Q, reject p = false) → Prefix Q X N → False

theorem closeAuto {reject : ℕ → Bool} {fuel N : ℕ} {X : List ℕ} (hN : 4 ≤ N)
    (checked : autoCheck reject fuel X N = true) : NoPrefix reject X N :=
  fun _ R hr h => autoSound R hr fuel X N hN h checked

theorem closeJump {reject : ℕ → Bool} {N M : ℕ} {X : List ℕ} (hN : 4 ≤ N)
    (step : nextAllowed reject X N = M) (child : NoPrefix reject X M) : NoPrefix reject X N := by
  intro Q R hr h
  apply child Q R hr
  rw [← step]
  exact prefix_jump R hr hN h

theorem closeSplit {reject : ℕ → Bool} {N : ℕ} {X : List ℕ}
    (yes : NoPrefix reject (N::X) (N+1)) (no : NoPrefix reject X (N+1)) : NoPrefix reject X N := by
  intro Q R hr h
  by_cases hn : N ∈ Q
  · exact yes Q R hr (prefix_include h hn)
  · exact no Q R hr (prefix_exclude h hn)

end Search243

end

section

/- A finite search checker for successor products with a marked set of unavailable labels. -/

namespace Search243.LockCheck
open Finset

def valCost (p : ℕ) : ℕ :=
  if (p+1)%81=0 then 4 else if (p+1)%27=0 then 3 else
  if (p+1)%9=0 then 2 else if (p+1)%3=0 then 1 else 0

def rem (X : List ℕ) : ℕ := 4 - (X.map valCost).sum
def free (X Z : List ℕ) : List ℕ := (avail X).filter fun r => !Z.contains r

def upper (reject : ℕ → Bool) (H want : ℕ) (X Z : List ℕ) (N : ℕ) : Bool :=
  let m := want - Z.length
  let k := rem X - m
  let F := free X Z
  let cap := 16*N
  let rows := RootFloor.table reject N cap 7 F k
  let lo r := RootFloor.lookup cap r rows
  let v := F.map lo
  decide (128*(H+1)*num X*tailNumer v (lo 3) (lo 0) k*(N+1)^m <
    243*H*X.prod*tailDenom v (lo 3) (lo 0) k*N^m)

def jumpOK (reject : ℕ → Bool) (X Z : List ℕ) (N M : ℕ) : Bool :=
  decide (N ≤ M ∧ M ≤ 2*N-1) &&
    (raw N (rem X) (free X Z)).all (fun q => decide (q<N ∨ M≤q) || reject q)

inductive Tree where
  | budget | excess | under
  | jump (M : ℕ) (after : Tree)
  | split (yes no : Tree)
  | mark (marked ordinary absent : Tree)

def check (reject : ℕ → Bool) (H want : ℕ) (X Z : List ℕ) (N : ℕ) : Tree → Bool
  | .budget => decide (rem X < want-Z.length)
  | .excess => decide (243*X.prod ≤ 128*num X)
  | .under => upper reject H want X Z (metricFloor X N)
  | .jump M t => jumpOK reject X Z (metricFloor X N) M && check reject H want X Z M t
  | .split y n =>
    let L := metricFloor X N
    decide (want ≤ Z.length ∨ L%3 ≠ 2) &&
      (check reject H want (L::X) Z (L+1) y && check reject H want X Z (L+1) n)
  | .mark m y n =>
    let L := metricFloor X N
    check reject H want (L::X) (L::Z) (L+1) m &&
      (check reject H want (L::X) Z (L+1) y && check reject H want X Z (L+1) n)

structure Model (Q D : Finset ℕ) (reject : ℕ → Bool) (H want : ℕ) : Prop where
  sub : D ⊆ Q
  count : D.card = want
  charge : ∀ d ∈ D, d % 3 = 2
  accepted : ∀ p ∈ Q, reject p = false
  excess : ∀ X N, Prefix Q X N → 128*num X < 243*X.prod
  budget : ∀ X Z N, Prefix Q X N → Prefix D Z N → want - Z.length ≤ rem X
  metric : ∀ X N, Prefix Q X N → Prefix Q X (metricFloor X N)
  scan : ∀ X Z N, 4 ≤ N → Prefix Q X N → Prefix D Z N →
    ∀ p ∈ Q, N ≤ p → p < 2*N-1 → p ∈ raw N (rem X) (free X Z)
  upper_false : ∀ X Z N, 4 ≤ N → Prefix Q X N → Prefix D Z N →
    upper reject H want X Z N = false

theorem advance_sub {Q D : Finset ℕ} {X Z : List ℕ} {N L : ℕ} (sub : D ⊆ Q)
    (hl : N ≤ L) (px : Prefix Q X N) (pz : Prefix D Z N) (qx : Prefix Q X L) :
    Prefix D Z L := by
  refine ⟨pz.1,?_⟩
  intro r
  rw [pz.2]
  constructor
  · exact fun ⟨d,h⟩ => ⟨d,h.trans_le hl⟩
  · exact fun ⟨d,h⟩ => ⟨d,((px.2 r).mp ((qx.2 r).mpr ⟨sub d,h⟩)).2⟩

theorem no_mark {D : Finset ℕ} {Z : List ℕ} {N want : ℕ} (count : D.card = want)
    (c : ∀ d ∈ D, d%3=2) (pref : Prefix D Z N)
    (guard : want ≤ Z.length ∨ N%3 ≠ 2) : N ∉ D := by
  intro mem
  rcases guard with full | bad
  · have sub : Z.toFinset ⊆ D := fun q h => ((pref.2 q).mp (List.mem_toFinset.mp h)).1
    have nz : N ∉ Z.toFinset := fun h => (Nat.lt_irrefl N) ((pref.2 N).mp (List.mem_toFinset.mp h)).2
    have ss : Z.toFinset ⊂ D := Finset.ssubset_iff_of_subset sub |>.mpr ⟨N,mem,nz⟩
    have lt := Finset.card_lt_card ss
    rw [List.toFinset_card_of_nodup pref.1,count] at lt
    omega
  · exact bad (c N mem)

theorem jump_prefix {Q D : Finset ℕ} {reject H w X Z N M}
    (model : Model Q D reject H w) (n4 : 4 ≤ N)
    (px : Prefix Q X N) (pz : Prefix D Z N)
    (ok : jumpOK reject X Z N M = true) : N ≤ M ∧ Prefix Q X M := by
  obtain ⟨⟨hNM,hM⟩,tab⟩ := (show (_ ∧ _) ∧ _ by simpa only [jumpOK,Bool.and_eq_true,decide_eq_true_eq] using ok)
  refine ⟨hNM,px.1,?_⟩
  intro p
  rw [px.2]
  constructor
  · exact fun ⟨pq,lt⟩ => ⟨pq,lt.trans_le hNM⟩
  rintro ⟨pq,lt⟩
  refine ⟨pq,?_⟩
  by_contra! above
  have hit := model.scan _ _ _ n4 px pz p pq above (lt.trans_le hM)
  have h := List.all_eq_true.mp tab p hit
  simp [not_lt_of_ge above,not_le_of_gt lt,model.accepted p pq] at h

theorem sound {Q D : Finset ℕ} {reject H w} (model : Model Q D reject H w)
    (t : Tree) (X Z : List ℕ) (N : ℕ) (n4 : 4 ≤ N)
    (px : Prefix Q X N) (pz : Prefix D Z N)
    (yes : check reject H w X Z N t = true) : False := by
  induction t generalizing X Z N
  all_goals
    have nL : N ≤ metricFloor X N := Nat.le_max_left ..
    have l4 := n4.trans nL
    have qL := model.metric X N px
    have dL := advance_sub model.sub nL px pz qL
  case budget => exact (Nat.not_lt_of_ge (model.budget X Z N px pz)) (of_decide_eq_true yes)
  case excess => exact (Nat.not_le.mpr (model.excess X N px)) (of_decide_eq_true yes)
  case under =>
    change upper reject H w X Z (metricFloor X N) = true at yes
    rw [model.upper_false _ _ _ l4 qL dL] at yes
    contradiction
  case jump M t ih =>
    obtain ⟨pass,ok⟩ := (show _ ∧ _ by simpa only [check,Bool.and_eq_true] using yes)
    obtain ⟨hM,qM⟩ := jump_prefix model l4 qL dL pass
    exact ih _ _ _ (l4.trans hM) qM (advance_sub model.sub hM qL dL qM) ok
  case split y n hy hn =>
    obtain ⟨guard,py,pn⟩ := (show _ ∧ _ ∧ _ by simpa only [check,Bool.and_eq_true,decide_eq_true_eq] using yes)
    let L := metricFloor X N
    have absent := no_mark model.count model.charge dL guard
    by_cases mem : L ∈ Q
    · exact hy _ _ _ (by omega) (prefix_include qL mem) (prefix_exclude dL absent) py
    · exact hn _ _ _ (by omega) (prefix_exclude qL mem) (prefix_exclude dL absent) pn
  case mark m y n hm hy hn =>
    obtain ⟨pm,py,pn⟩ := (show _ ∧ _ ∧ _ by simpa only [check,Bool.and_eq_true] using yes)
    let L := metricFloor X N
    by_cases md : L ∈ D
    · exact hm _ _ _ (by omega) (prefix_include qL (model.sub md)) (prefix_include dL md) pm
    by_cases mq : L ∈ Q
    · exact hy _ _ _ (by omega) (prefix_include qL mq) (prefix_exclude dL md) py
    · exact hn _ _ _ (by omega) (prefix_exclude qL mq) (prefix_exclude dL md) pn

end Search243.LockCheck

end

section

/- Distinct open labels supply separate lower bounds on the first prime in each chain. -/

open Finset

namespace OMA.HeteroTail
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def ordinary (p : ℕ) := (p+1).primeFactors.filter (fun t => 5 ≤ t)

def top (p : ℕ) : ℕ := if h : (ordinary p).Nonempty then (ordinary p).max' h else 0

theorem top_mem {p : ℕ} (ht : top p ≠ 0) : top p ∈ ordinary p := by
  by_cases h : (ordinary p).Nonempty
  · simpa [top,h] using (Finset.max'_mem (ordinary p) h)
  · simp [top,h] at ht

theorem le_top {p q : ℕ} (hq : q ∈ ordinary p) : q ≤ top p := by
  rw [top, dif_pos ⟨q,hq⟩]
  exact Finset.le_max' _ q hq

def B (n : ℕ) : ℚ := ((n:ℚ)+1)/((n:ℚ)-1)

private theorem one_le_B {n : ℕ} (hn : 2 ≤ n) : 1 ≤ B n := by
  have hn' : (2:ℚ) ≤ n := by exact_mod_cast hn
  dsimp [B]
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The largest ordinary divisor defines one chosen edge per prime. Every external edge
has its own certified lower bound on its incident prime. A separate common lower bound
is permitted for the pure ternary and pure Mersenne heads. -/
theorem bound (Q O : Finset ℕ) (N k : ℕ) (lo : ℕ → ℕ) (hN : 4 ≤ N)
    (hlo : ∀ r ∈ O, 2 ≤ lo r) (h3 : 2 ≤ lo 3) (h0 : 4 ≤ lo 0)
    (hQ : ∀ p ∈ Q, p.Prime) (hge : ∀ p ∈ Q, N ≤ p)
    (budget : (∑ p ∈ Q, (p+1).factorization 3) ≤ k)
    (child : ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ p ∈ Q, c ∣ p+1 →
      (c ∈ Q ∨ c ∈ O) ∧ ∀ r ∈ Q, c ∣ r+1 → r=p)
    (heads : ∀ p ∈ Q, top p ∉ Q → lo (if top p = 0 ∧ 3 ∣ p+1 then 3 else top p) ≤ p) :
    (∏ p ∈ Q, (1+1/(p:ℚ))) ≤ (∏ r ∈ O, B (lo r)) * B (lo 3)^k *
      (((lo 0:ℕ):ℚ)+1)/(((lo 0:ℕ):ℚ)-3) := by
  classical
  have props {p : ℕ} (ht : top p ≠ 0) : (top p).Prime ∧ 5 ≤ top p ∧ top p ∣ p+1 := by
    obtain ⟨hm,hle⟩ := Finset.mem_filter.mp (top_mem ht)
    exact ⟨Nat.prime_of_mem_primeFactors hm,hle,Nat.dvd_of_mem_primeFactors hm⟩
  have edge {q : ℕ} (hq : q ∈ Q) (ht : top q ≠ 0) :=
    child _ (props ht).1 (props ht).2.1 q hq (props ht).2.2
  have nz {p : ℕ} (h : top p ∈ Q) : top p ≠ 0 := (hQ _ h).ne_zero
  have twice {p : ℕ} (hp : p ∈ Q) (ht : top p ∈ Q) : 2*top p ≤ p+1 := by
    have hg := hge p hp
    have hg' := hge _ ht
    exact two_mul_le (hQ _ ht) (by omega) (hQ _ hp) (by omega) (props (nz ht)).2.2
  let L := Q.filter (fun q => top q ∉ Q)
  have LQ : L ⊆ Q := Finset.filter_subset _ _
  have path : (∏ p ∈ Q, (1+1/(p:ℚ))) ≤ ∏ p ∈ L, B p :=
    path_bound top B Q.card Q rfl (fun q hq => (hQ q hq).pos)
      (fun p hp ht => by have := twice hp ht; have := (hQ _ ht).two_le; omega)
      (fun p hp q hq ht he => ((edge hp (nz ht)).2 q hq (he ▸ (props (nz (he ▸ ht))).2.2)).symm)
      (fun q hq => one_add_le_B (hQ q hq).two_le)
      (fun q hq ht => B_step (hQ _ ht).two_le (twice hq ht))
  let A := L.filter (fun p => top p ≠ 0)
  let C := L.filter (fun p => ¬top p ≠ 0)
  let D := C.filter (fun p => 3 ∣ p+1)
  let M := C.filter (fun p => ¬3 ∣ p+1)
  have AL : A ⊆ L := Finset.filter_subset _ _
  have CL : C ⊆ L := Finset.filter_subset _ _
  have DC : D ⊆ C := Finset.filter_subset _ _
  have MC : M ⊆ C := Finset.filter_subset _ _
  have outside {q} (hq : q ∈ A) : top q ∈ O :=
    ((edge (LQ (AL hq)) (mem_filter.mp hq).2).1).resolve_left (mem_filter.mp (AL hq)).2
  have headL {q} (hq : q ∈ L) := heads q (LQ hq) (mem_filter.mp hq).2
  have aBound : (∏ q ∈ A, B q) ≤ ∏ r ∈ O, B (lo r) := by
    calc
      _ ≤ ∏ q ∈ A, B (lo (top q)) := Finset.prod_le_prod
        (fun q hq => B_nonneg (hQ q (LQ (AL hq))).pos) (fun q hq => by
          apply B_anti (hlo _ (outside hq))
          simpa [(mem_filter.mp hq).2] using headL (AL hq))
      _ = ∏ r ∈ A.image top, B (lo r) := by
        symm
        apply Finset.prod_image
        intro x hx y hy he
        exact ((edge (LQ (AL hx)) (mem_filter.mp hx).2).2 y (LQ (AL hy))
          (he ▸ (props (mem_filter.mp hy).2).2.2)).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le (by
        intro r hr; obtain ⟨q,hq,rfl⟩ := mem_image.mp hr; exact outside hq)
        (by intro r hr; obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
            exact (by norm_num : (0:ℚ) ≤ 1).trans (one_le_B (hlo _ (outside hq))))
        (fun r hr _ => one_le_B (hlo r hr))
  have dCard : D.card ≤ k := calc
    D.card = ∑ _ ∈ D, 1 := by simp
    _ ≤ ∑ q ∈ D, (q+1).factorization 3 := Finset.sum_le_sum fun q hq =>
      Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) (mem_filter.mp hq).2
    _ ≤ ∑ q ∈ Q, (q+1).factorization 3 := Finset.sum_le_sum_of_subset_of_nonneg
      (DC.trans (CL.trans LQ)) (by simp)
    _ ≤ k := budget
  have dBound : (∏ q ∈ D, B q) ≤ B (lo 3)^k := by
    refine le_trans ?_ (pow_le_pow_right₀ (one_le_B h3) dCard)
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod (fun q hq => B_nonneg (hQ q (LQ (CL (DC hq)))).pos)
    intro q hq
    apply B_anti h3
    simpa [not_not.mp (mem_filter.mp (DC hq)).2, (mem_filter.mp hq).2]
      using headL (CL (DC hq))
  have mBound : (∏ q ∈ M, B q) ≤ (((lo 0:ℕ):ℚ)+1)/(((lo 0:ℕ):ℚ)-3) := by
    have pure {p : ℕ} (hp : p ∈ M) : p+1 = 2^(p+1).primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p)
      intro t ht hd
      by_contra hn
      have ht3 : t ≠ 3 := fun he => (mem_filter.mp hp).2 (he ▸ hd)
      have ht5 : 5 ≤ t := by have := ht.two_le; have := ht.eq_two_or_odd; omega
      have mem : t ∈ ordinary p := mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨ht,hd,Nat.succ_ne_zero p⟩,ht5⟩
      have := le_top mem
      rw [not_not.mp (mem_filter.mp (MC hp)).2] at this
      omega
    apply tail_bound _ _ _ rfl h0 (fun q hq => by
      simpa [not_not.mp (mem_filter.mp (MC hq)).2,(mem_filter.mp hq).2] using headL (CL (MC hq)))
    intro p hp q hq hpq
    have ep := pure hp
    have eq := pure hq
    have ex : (p+1).primeFactorsList.length < (q+1).primeFactorsList.length := by
      by_contra! hle
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
      omega
    have e := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt ex)
    rw [pow_succ] at e
    omega
  apply path.trans
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => top q ≠ 0) B]
  change (∏ p ∈ A, B p) * (∏ p ∈ C, B p) ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not C (fun q => 3 ∣ q+1) B]
  have ad0 : 0 ≤ ∏ q ∈ D, B q := Finset.prod_nonneg fun q hq => B_nonneg (hQ q (LQ (CL (DC hq)))).pos
  have am0 : 0 ≤ ∏ q ∈ M, B q := Finset.prod_nonneg fun q hq => B_nonneg (hQ q (LQ (CL (MC hq)))).pos
  have a0 : 0 ≤ ∏ r ∈ O, B (lo r) := Finset.prod_nonneg fun r hr => by linarith [one_le_B (hlo r hr)]
  have pos := pow_nonneg (le_trans (by norm_num : (0:ℚ) ≤ 1) (one_le_B h3)) k
  rw [← mul_assoc, mul_div_assoc]
  exact mul_le_mul (mul_le_mul aBound dBound ad0 a0) mBound am0 (mul_nonneg a0 pos)

end OMA.HeteroTail

end

section

/- Candidate screening and successor floors for a prime support with reserved labels. -/

namespace Search243.MarkedShape
open Finset OMA.HeteroTail

theorem scan {Q D : Finset ℕ} {X F : List ℕ} {N k : ℕ}
    (pr : ∀ p ∈ Q, p.Prime) (n4 : 4 ≤ N) (pref : Prefix Q X N)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ q ∈ Q, (q+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (reserved : ∀ r ∈ D, ∀ p ∈ Q, ¬r ∣ p+1)
    (free : ∀ r ∈ avail X, r ∉ D → r ∈ F)
    (ternary : (∑ q ∈ Q \ X.toFinset, (q+1).factorization 3) ≤ k)
    {p : ℕ} (hp : p ∈ Q) (lo : N ≤ p) (hi : p < 2*N-1) : p ∈ raw N k F := by
  have ps : p ∈ Q \ X.toFinset := mem_sdiff.mpr
    ⟨hp,fun hx => lo.not_gt ((pref.2 p).mp (List.mem_toFinset.mp hx)).2⟩
  apply shape (pr p hp) lo n4 hi
  · exact (Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization 3)
      (fun _ _ => Nat.zero_le _) ps).trans ternary
  · intro r rp r5 dv
    obtain ⟨hr,one⟩ := ledger_shape_factors pr pref.2 ledger hp lo hi n4 r rp r5 dv
    exact ⟨free r hr (fun rd => reserved r rd p hp dv),one⟩

private theorem successor_form {p : ℕ}
    (simple : ∀ r ∈ ordinary p, (p+1).factorization r = 1) :
    p+1 = 2^(p+1).factorization 2 *
      (3^(p+1).factorization 3 * (∏ r ∈ ordinary p, r)) := by
  let n := p+1
  let S := ordinary p
  have cover : n.primeFactors ⊆ insert 2 (insert 3 S) := by
    intro c hc
    by_cases two : c = 2
    · simp [two]
    by_cases three : c = 3
    · simp [three]
    have pc := Nat.prime_of_mem_primeFactors hc
    have four : c ≠ 4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ pc)
    have five : 5 ≤ c := by have := pc.two_le; omega
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hc,five⟩))
  have expand := Finset.prod_subset (f := fun c => c^n.factorization c) cover (by
    intro c _ outside
    have z : n.factorization c = 0 := by simpa [← Finsupp.notMem_support_iff] using outside
    simp [z])
  calc
    n = _ := (Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p)).trans expand
    _ = _ := by
      rw [Finset.prod_insert (by simp [S,ordinary]), Finset.prod_insert (by simp [S,ordinary])]
      congr 2
      exact Finset.prod_congr rfl fun r hr => by simp [show n.factorization r = 1 from simple r hr]

theorem floor {Q D : Finset ℕ} {X F : List ℕ} {N k cap fuel p : ℕ} {reject : ℕ → Bool}
    (pr : ∀ r ∈ Q, r.Prime) (n4 : 4 ≤ N) (pref : Prefix Q X N)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ q ∈ Q, (q+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (reserved : ∀ r ∈ D, ∀ q ∈ Q, ¬r ∣ q+1)
    (free : ∀ r ∈ avail X, r ∉ D → r ∈ F)
    (ternary : (∑ q ∈ (Q \ X.toFinset) \ D, (q+1).factorization 3) ≤ k)
    (hp : p ∈ (Q \ X.toFinset) \ D) (ok : reject p = false)
    (head : top p ∉ (Q \ X.toFinset) \ D) :
    RootFloor.lookup cap (if top p = 0 ∧ 3 ∣ p+1 then 3 else top p)
      (RootFloor.table reject N cap fuel F k) ≤ p := by
  classical
  have ps := (mem_sdiff.mp hp).1
  obtain ⟨pq,px⟩ := mem_sdiff.mp ps
  have ge : N ≤ p := by
    by_contra! lt
    exact px (List.mem_toFinset.mpr ((pref.2 p).mpr ⟨pq,lt⟩))
  have sub : X.toFinset ⊆ Q := fun r hr => ((pref.2 r).mp (List.mem_toFinset.mp hr)).1
  have front {r : ℕ} (hr : r ∈ ordinary p) :
      (r ∈ Q \ X.toFinset ∨ r ∈ (avail X).toFinset) ∧ r ∉ D ∧ (p+1).factorization r = 1 := by
    obtain ⟨rf,r5⟩ := mem_filter.mp hr
    have rp := Nat.prime_of_mem_primeFactors rf
    have div := Nat.dvd_of_mem_primeFactors rf
    have one : (∑ q ∈ Q, (q+1).factorization r) ≤ 1 :=
      (ledger r rp r5).trans (by split <;> omega)
    have low := rp.factorization_pos_of_dvd (Nat.succ_ne_zero p) div
    have high := (Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization r)
      (fun _ _ => Nat.zero_le _) pq).trans one
    exact ⟨(ledger_frontier_child sub ledger rp r5 ps div).1,fun rd => reserved r rd p pq div,le_antisymm high low⟩
  have ordinary_free {r : ℕ} (hr : r ∈ ordinary p) : r ∈ F := by
    have nz : top p ≠ 0 := by
      have lower := le_top hr
      have five := (Finset.mem_filter.mp hr).2
      omega
    obtain ⟨whereTop,unmarked,_⟩ := front (top_mem nz)
    have a : top p ∈ (avail X).toFinset := whereTop.resolve_left (fun h => head (mem_sdiff.mpr ⟨h,unmarked⟩))
    have lt := (le_top hr).trans_lt ((pref.2 _).mp (List.mem_filter.mp (List.mem_toFinset.mp a)).1).2
    obtain ⟨w,rm,_⟩ := front hr
    apply free r _ rm
    apply List.mem_toFinset.mp
    apply w.resolve_left
    intro rs
    obtain ⟨rq,rx⟩ := mem_sdiff.mp rs
    exact rx (List.mem_toFinset.mpr ((pref.2 _).mpr ⟨rq,lt⟩))
  have even : 2 ∣ p+1 := by
    obtain ⟨i,hi⟩ := (pr p pq).odd_of_ne_two (by omega)
    exact ⟨i+1,by omega⟩
  have ha := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) even
  have hj := (Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization 3)
    (fun _ _ => Nat.zero_le _) hp).trans ternary
  have pos (r) (hr : r ∈ ordinary p) : 0 < r := Nat.lt_of_lt_of_le (by decide : 0 < 5) (mem_filter.mp hr).2
  have bound := RootFloor.root_floor (cap:=cap) (fuel:=fuel) (ordinary p) ge ok
    (fun _ hr => ordinary_free hr) pos ha hj (successor_form fun _ hr => (front hr).2.2)
  rw [RootFloor.label_eq pos] at bound
  by_cases ne : (ordinary p).Nonempty
  · have ht : top p = (ordinary p).max' ne := by simp [top,ne]
    have nz := (pos _ ((ordinary p).max'_mem ne)).ne'
    simpa [ne,ht,nz] using bound
  · have ht : top p = 0 := by simp [top,ne]
    by_cases dv : 3 ∣ p+1
    · have hv := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) dv
      simpa [ne,ht,dv,hv.ne'] using bound
    · have z := Nat.factorization_eq_zero_of_not_dvd dv
      simpa [ne,ht,dv,z] using bound

end Search243.MarkedShape

end

section

/- Remaining ternary valuation and the number of charged reserved primes outside a prefix. -/

namespace Search243.MarkedWeights
open Finset

/-- The amount a prefix prime spends from a total ternary budget of four. -/
def valCost4 (p : ℕ) : ℕ :=
  if (p+1)%81=0 then 4 else if (p+1)%27=0 then 3 else
    if (p+1)%9=0 then 2 else if (p+1)%3=0 then 1 else 0

def remaining (X : List ℕ) : ℕ := 4 - (X.map valCost4).sum

theorem prefix_sum {Q : Finset ℕ} {X : List ℕ} (hn : X.Nodup) (hX : X.toFinset ⊆ Q)
    (ternary : ∑ q ∈ Q, (q+1).factorization 3 ≤ 4) :
    (X.map valCost4).sum = ∑ q ∈ X.toFinset, (q+1).factorization 3 := by
  rw [← List.sum_toFinset _ hn]
  apply Finset.sum_congr rfl
  intro q hq
  have hv : (q+1).factorization 3 ≤ 4 :=
    (Finset.single_le_sum (f := fun p : ℕ => (p+1).factorization 3)
      (fun _ _ => Nat.zero_le _) (hX hq)).trans ternary
  have d (i : ℕ) : (q+1) % (3^i) = 0 ↔ i ≤ (q+1).factorization 3 := by
    rw [← Nat.dvd_iff_mod_eq_zero,Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)]
  have d1 := d 1
  have d2 := d 2
  have d3 := d 3
  have d4 := d 4
  norm_num at d1 d2 d3 d4
  unfold valCost4
  split_ifs <;> omega

theorem suffix_le {Q : Finset ℕ} {X : List ℕ} (hn : X.Nodup) (hX : X.toFinset ⊆ Q)
    (ternary : ∑ q ∈ Q, (q+1).factorization 3 ≤ 4) :
    ∑ q ∈ Q \ X.toFinset, (q+1).factorization 3 ≤ remaining X := by
  have total := Finset.sum_sdiff hX (f := fun q : ℕ => (q+1).factorization 3)
  rw [remaining, prefix_sum hn hX ternary]
  omega

theorem pending_le {Q D : Finset ℕ} {X : List ℕ} (hn : X.Nodup) (hX : X.toFinset ⊆ Q)
    (ternary : ∑ q ∈ Q, (q+1).factorization 3 ≤ 4) (sub : D ⊆ Q)
    (charged : ∀ p ∈ D, 3 ∣ p+1) : (D \ X.toFinset).card ≤ remaining X := by
  have incl : D \ X.toFinset ⊆ Q \ X.toFinset := fun p hp =>
    mem_sdiff.mpr ⟨sub (mem_sdiff.mp hp).1, (mem_sdiff.mp hp).2⟩
  calc
    _ = ∑ _ ∈ D \ X.toFinset, 1 := by simp
    _ ≤ ∑ q ∈ D \ X.toFinset, (q+1).factorization 3 :=
      sum_le_sum fun q hq => Nat.prime_three.factorization_pos_of_dvd
        (Nat.succ_ne_zero q) (charged _ (mem_sdiff.mp hq).1)
    _ ≤ ∑ q ∈ Q \ X.toFinset, (q+1).factorization 3 :=
      sum_le_sum_of_subset_of_nonneg incl (by simp)
    _ ≤ _ := suffix_le hn hX ternary

theorem pending_eq {D : Finset ℕ} {Z X : List ℕ} (hn : Z.Nodup)
    (marks : Z.toFinset = D ∩ X.toFinset) :
    (D \ X.toFinset).card = D.card - Z.length := by
  have dif : D \ X.toFinset = D \ Z.toFinset := by
    ext x
    simp only [marks, mem_sdiff, mem_inter]
    tauto
  rw [dif, card_sdiff_of_subset (marks ▸ inter_subset_left), List.toFinset_card_of_nodup hn]

/-- Every pending mark pays a ternary unit before ordinary suffix roots are considered. -/
theorem unmarked_suffix_le {Q D : Finset ℕ} {X : List ℕ} (hn : X.Nodup)
    (hX : X.toFinset ⊆ Q) (ternary : ∑ q ∈ Q, (q+1).factorization 3 ≤ 4)
    (sub : D ⊆ Q) (charged : ∀ p ∈ D, 3 ∣ p+1) :
    (∑ q ∈ (Q \ X.toFinset) \ (D \ X.toFinset), (q+1).factorization 3) ≤
      remaining X - (D \ X.toFinset).card := by
  have incl : D \ X.toFinset ⊆ Q \ X.toFinset := fun p hp =>
    mem_sdiff.mpr ⟨sub (mem_sdiff.mp hp).1, (mem_sdiff.mp hp).2⟩
  have spent : (D \ X.toFinset).card ≤ ∑ p ∈ D \ X.toFinset, (p+1).factorization 3 := calc
    _ = ∑ _ ∈ D \ X.toFinset, 1 := by simp
    _ ≤ _ := sum_le_sum fun p hp => Nat.prime_three.factorization_pos_of_dvd
      (Nat.succ_ne_zero p) (charged _ (mem_sdiff.mp hp).1)
  have total := Finset.sum_sdiff incl (f := fun p : ℕ => (p+1).factorization 3)
  have available := suffix_le hn hX ternary
  omega

end Search243.MarkedWeights

end

section

/- An upper weight bound for suffixes containing reserved ternary-charged primes. -/

namespace OMA.MarkedTail
open Finset OMA.HeteroTail

/-- Reserved primes consume one ternary unit each and cannot serve as a
successor label. Their individual weights are bounded directly at the suffix
threshold. The ordinary chain analysis then uses the remaining ternary units. -/
theorem bound (V D O : Finset ℕ) (N k : ℕ) (lo : ℕ → ℕ) (hN : 4≤N)
    (hlo : ∀ r∈O, 2≤lo r) (h3 : 2≤lo 3) (h0 : 4≤lo 0)
    (prime : ∀ p∈V, p.Prime) (ge : ∀ p∈V, N≤p)
    (budget : (∑ p∈V, (p+1).factorization 3) ≤ k)
    (child : ∀ c : ℕ, c.Prime → 5≤c → ∀ p∈V, c∣p+1 →
      (c∈V ∨ c∈O) ∧ ∀ r∈V, c∣r+1 → r=p)
    (sub : D⊆V) (charge : ∀ r∈D, 3∣r+1)
    (unused : ∀ r∈D, ∀ p∈V, ¬r∣p+1)
    (heads : ∀ p∈V\D, top p∉V → lo (if top p=0 ∧ 3∣p+1 then 3 else top p) ≤ p) :
    (∏p∈V,(1+1/(p:ℚ))) ≤ (((N:ℚ)+1)/N)^D.card *
      ((∏r∈O, B (lo r)) * B (lo 3)^(k-D.card) * (((lo 0):ℚ)+1)/(((lo 0):ℚ)-3)) := by
  classical
  have spent : D.card ≤ ∑ r∈D, (r+1).factorization 3 := calc
    D.card = ∑ _ ∈ D, 1 := by simp
    _ ≤ _ := sum_le_sum fun r hr => Nat.prime_three.factorization_pos_of_dvd
      (Nat.succ_ne_zero r) (charge r hr)
  have total : (∑p∈V\D,(p+1).factorization 3)+(∑p∈D,(p+1).factorization 3) =
      ∑p∈V,(p+1).factorization 3 := sum_sdiff sub
  have rest := OMA.HeteroTail.bound (V\D) O N (k-D.card) lo hN hlo h3 h0
    (fun p hp => prime p (mem_sdiff.mp hp).1) (fun p hp => ge p (mem_sdiff.mp hp).1)
    (by omega) (fun c pc lc p hp dv => by
      have pV := (mem_sdiff.mp hp).1
      obtain ⟨edge,unique⟩ := child c pc lc p pV dv
      refine ⟨edge.imp_left (fun cV => mem_sdiff.mpr ⟨cV,fun cD => unused c cD p pV dv⟩), ?_⟩
      exact fun r hr => unique r (mem_sdiff.mp hr).1) (fun p hp outside => by
        apply heads p hp
        intro tV
        have nz := (prime _ tV).ne_zero
        have dv := Nat.dvd_of_mem_primeFactors (mem_filter.mp (top_mem nz)).1
        exact outside (mem_sdiff.mpr ⟨tV,fun tD => unused _ tD p (mem_sdiff.mp hp).1 dv⟩))
  have npos : (0:ℚ)<N := by exact_mod_cast (by omega : 0<N)
  have marks : (∏p∈D,(1+1/(p:ℚ))) ≤ (((N:ℚ)+1)/N)^D.card := by
    rw [← prod_const]
    apply prod_le_prod (fun _ _ => by positivity)
    intro p hp
    have inv := one_div_le_one_div_of_le npos (by exact_mod_cast ge p (sub hp) : (N:ℚ)≤p)
    calc 1 + 1/(p:ℚ) ≤ 1 + 1/(N:ℚ) := by linarith
      _ = ((N:ℚ)+1)/N := by field_simp
  rw [← prod_sdiff sub (f:=fun p : ℕ => 1+1/(p:ℚ)), mul_comm _ (∏p∈D,(1+1/(p:ℚ)))]
  exact mul_le_mul marks rest (prod_nonneg fun _ _ => by positivity) (by positivity)

end OMA.MarkedTail

end

section

/- Exact integer inequalities for the product bounds of ordinary and reserved suffix primes. -/

namespace Search243.MarkedArithmetic
open Finset OMA.HeteroTail

private theorem tailFraction (O : List ℕ) (lo : ℕ → ℕ) (k : ℕ)
    (hn : O.Nodup) (lc : ∀ t, 4 ≤ lo t) :
    ((∏ r ∈ O.toFinset, (((lo r:ℕ):ℚ)+1)/(((lo r:ℕ):ℚ)-1)) *
      ((((lo 3:ℕ):ℚ)+1)/(((lo 3:ℕ):ℚ)-1))^k * (((lo 0:ℕ):ℚ)+1)) /
      (((lo 0:ℕ):ℚ)-3) =
    (tailNumer (O.map lo) (lo 3) (lo 0) k : ℚ) /
      (tailDenom (O.map lo) (lo 3) (lo 0) k : ℚ) := by
  have one t : 1 ≤ lo t := by have := lc t; omega
  have three : 3 ≤ lo 0 := by have := lc 0; omega
  have pn : (∏ r ∈ O.toFinset, (((lo r:ℕ):ℚ)+1)) = (((O.map lo).map (·+1)).prod : ℕ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (List.prod_toFinset (fun r => lo r + 1) hn)
    simpa only [Nat.cast_prod,Nat.cast_add,Nat.cast_one,List.map_map,Function.comp_def] using h
  have pd : (∏ r ∈ O.toFinset, (((lo r:ℕ):ℚ)-1)) = (((O.map lo).map (·-1)).prod : ℕ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (List.prod_toFinset (fun r => lo r - 1) hn)
    simpa only [Nat.cast_prod,Nat.cast_sub (one _),Nat.cast_one,List.map_map,Function.comp_def] using h
  rw [Finset.prod_div_distrib,pn,pd]
  simp only [tailNumer,tailDenom,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub (one _), Nat.cast_sub three,Nat.cast_ofNat,div_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ac_rfl

private theorem prefixWeight {X : List ℕ} (hn : X.Nodup) (pos : ∀ p ∈ X.toFinset, 0 < p) :
    (∏ p ∈ X.toFinset, (1+1/(p:ℚ))) = (num X:ℚ)/X.prod := by
  have eq : (∏ p ∈ X.toFinset, (1+1/(p:ℚ))) = ∏ p ∈ X.toFinset, (((p:ℚ)+1)/p) := by
    apply prod_congr rfl
    intro p hp
    have pp : (0:ℚ)<p := by exact_mod_cast pos p hp
    field_simp
  rw [eq,Finset.prod_div_distrib]
  have pn : (∏ p ∈ X.toFinset, (p+1)) = num X := List.prod_toFinset _ hn
  have pd : (∏ p ∈ X.toFinset, p) = X.prod := by simpa using List.prod_toFinset id hn
  have cn := congrArg (Nat.cast : ℕ → ℚ) pn
  have cd := congrArg (Nat.cast : ℕ → ℚ) pd
  simp only [Nat.cast_prod,Nat.cast_add,Nat.cast_one] at cn cd
  rw [cn,cd]

/-- Clears all denominators in the locked suffix weight estimate. -/
theorem deficit_false {Q : Finset ℕ} {X : List ℕ} {H N k m : ℕ}
    (pr : ∀ q ∈ Q, q.Prime) (pref : Prefix Q X N)
    (F : List ℕ) (hnF : F.Nodup) (lo : ℕ → ℕ) (lc : ∀ r, 4 ≤ lo r)
    (hN : 4 ≤ N)
    (lower : (243/128 : ℚ)*((H:ℚ)/(H+1)) ≤ ∏ p ∈ Q, (((p:ℚ)+1)/p))
    (tail : (∏ p ∈ Q \ X.toFinset, (1+1/(p:ℚ))) ≤ (((N:ℚ)+1)/N)^m *
      ((∏ r ∈ F.toFinset, B (lo r)) * B (lo 3)^k * (((lo 0):ℚ)+1)/(((lo 0):ℚ)-3))) :
    ¬ 128*(H+1)*num X*tailNumer (F.map lo) (lo 3) (lo 0) k*(N+1)^m <
      243*H*X.prod*tailDenom (F.map lo) (lo 3) (lo 0) k*N^m := by
  classical
  have sub : X.toFinset ⊆ Q := fun p hp => ((pref.2 p).mp (List.mem_toFinset.mp hp)).1
  have prodPos : 0 < X.prod := List.prod_pos fun p hp => (pr p ((pref.2 p).mp hp).1).pos
  have crossQ : (∏ q ∈ Q, (((q:ℚ)+1)/q)) = ∏ q ∈ Q, (1+1/(q:ℚ)) := by
    apply prod_congr rfl
    intro q hq
    have qp : (0:ℚ)<q := by exact_mod_cast (pr q hq).pos
    field_simp
  rw [crossQ, ← Finset.prod_sdiff (f:=fun p : ℕ => 1+1/(p:ℚ)) sub,
    prefixWeight pref.1 (fun p hp => (pr p (sub hp)).pos)] at lower
  simp only [B] at tail
  rw [tailFraction F lo k hnF lc] at tail
  let v := F.map lo
  let A := tailNumer v (lo 3) (lo 0) k
  let D := tailDenom v (lo 3) (lo 0) k
  have denPos : 0 < D := by
    have p : 0 < (v.map (·-1)).prod := by
      apply List.prod_pos
      intro i hi
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
      have := lc t
      omega
    have h3 := lc 3
    have h0 := lc 0
    exact Nat.mul_pos (Nat.mul_pos p (pow_pos (by omega : 0 < lo 3-1) _)) (by omega)
  have bound : (243/128 : ℚ)*((H:ℚ)/(H+1)) ≤
      ((((N:ℚ)+1)/N)^m * ((A:ℚ)/D))*((num X:ℚ)/X.prod) :=
    lower.trans (mul_le_mul_of_nonneg_right tail (by positivity))
  rw [div_pow,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm] at bound
  have dp : (0:ℚ) < D := by exact_mod_cast denPos
  have xp : (0:ℚ) < X.prod := by exact_mod_cast prodPos
  have np : (0:ℚ) < N := by exact_mod_cast (show 0<N by omega)
  have cross := (div_le_div_iff₀ (by positivity) (by positivity)).mp bound
  apply not_lt.mpr
  change 243*H*X.prod*D*N^m ≤ 128*(H+1)*num X*A*(N+1)^m
  exact_mod_cast (show 243*(H:ℚ)*X.prod*D*(N:ℚ)^m ≤
      128*((H:ℚ)+1)*num X*A*((N:ℚ)+1)^m by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using cross)

end Search243.MarkedArithmetic

end

section

/- Strict excess and metric propagation for the marked-prefix checker. -/

namespace Search243.LockCheck
open Finset

/-- Bounding the whole support's weight also bounds every processed prefix. -/
theorem excess_of_upper {Q : Finset ℕ} (prime : ∀ p∈Q, p.Prime)
    (upper : (∏p∈Q,(((p:ℚ)+1)/p)) < 243/128) :
    ∀ X N, Prefix Q X N → 128*num X < 243*X.prod := by
  classical
  intro X N h
  have sub : X.toFinset ⊆ Q := fun p hp => ((h.2 p).mp (List.mem_toFinset.mp hp)).1
  have pos : 0<X.prod := List.prod_pos fun p hp => (prime p ((h.2 p).mp hp).1).pos
  have pn : (∏p∈X.toFinset,(p+1)) = num X := List.prod_toFinset _ h.1
  have pd : (∏p∈X.toFinset,p) = X.prod := by simpa using List.prod_toFinset id h.1
  have numQ := congrArg (Nat.cast : ℕ → ℚ) pn
  have denQ := congrArg (Nat.cast : ℕ → ℚ) pd
  simp only [Nat.cast_prod,Nat.cast_add,Nat.cast_one] at numQ denQ
  apply OMA.TailGap.integer_prefix pos _ upper
  rw [← numQ,← denQ,← prod_div_distrib]
  apply prod_le_prod_of_subset_of_one_le sub (fun _ _ => by positivity)
  exact fun p hp _ => (one_le_div (by exact_mod_cast (prime p hp).pos)).mpr (by linarith)

/-- The metric-floor argument of `Search243.prefix_metric`, using only its
strict prefix-excess hypothesis. -/
theorem metric_of_excess {Q : Finset ℕ}
    (excess : ∀ X N, Prefix Q X N → 128*num X < 243*X.prod) :
    ∀ X N, Prefix Q X N → Prefix Q X (metricFloor X N) := by
  intro X N h
  classical
  refine ⟨h.1, fun p => ?_⟩
  rw [h.2 p]
  constructor
  · exact fun ⟨hp,lt⟩ => ⟨hp,lt.trans_le (Nat.le_max_left ..)⟩
  rintro ⟨hp,lt⟩
  refine ⟨hp,?_⟩
  by_contra! hn
  let S := Q.filter (N ≤ ·)
  have pm : p ∈ S := mem_filter.mpr ⟨hp,hn⟩
  let m := S.min' ⟨p,pm⟩
  have hm : m ∈ S := S.min'_mem _
  have mq := (mem_filter.mp hm).1
  have nm := (mem_filter.mp hm).2
  have mp : m ≤ p := S.min'_le p pm
  have hmin {q} (hq : q ∈ Q) (nq : N ≤ q) : m ≤ q :=
    S.min'_le q (mem_filter.mpr ⟨hq,nq⟩)
  have add : Prefix Q (m::X) (m+1) := by
    refine ⟨List.nodup_cons.mpr ⟨fun hx => (not_lt_of_ge nm) ((h.2 m).mp hx).2,h.1⟩,?_⟩
    intro q
    simp only [List.mem_cons,h.2]
    constructor
    · rintro (rfl|⟨hq,qn⟩)
      · exact ⟨mq,by omega⟩
      · exact ⟨hq,by omega⟩
    · rintro ⟨hq,qm⟩
      by_cases qn : q<N
      · exact Or.inr ⟨hq,qn⟩
      · exact Or.inl (by have := hmin hq (by omega); omega)
  have hit := excess _ _ add
  simp only [num,List.map_cons,List.prod_cons] at hit
  have gap := excess _ _ h
  have le := Nat.sub_add_cancel gap.le
  have ub : 128*num X < (243*X.prod - 128*num X)*m := by
    change 128*((m+1)*num X) < 243*(m*X.prod) at hit
    nlinarith only [hit,congrArg (fun t : ℕ => t*m) le]
  have div : 128*num X/(243*X.prod - 128*num X) < m :=
    (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt gap)).mpr (by simpa [Nat.mul_comm] using ub)
  change p < max N _ at lt
  omega

end Search243.LockCheck

end

section

/- Cancel a set of forced prime factors and keep the successor contributions
from distinct donor primes, including donors assigned to the same root. -/

namespace OMA.CompositeLocks

theorem prod_primes_dvd (S : Finset ℕ) (b : ℕ)
    (hprime : ∀ s ∈ S, s.Prime) (hdvd : ∀ s ∈ S, s ∣ b) :
    (∏ s ∈ S, s) ∣ b := by
  by_cases hb : b = 0
  · simp [hb]
  have hsub : S ⊆ b.primeFactors := fun s hs =>
    Nat.mem_primeFactors.mpr ⟨hprime s hs, hdvd s hs, hb⟩
  exact (Finset.prod_dvd_prod_of_subset S b.primeFactors (fun s => s) hsub).trans
    (Nat.prod_primeFactors_dvd b)

theorem locked_divisibility (P S D : Finset ℕ) (B K : ℕ)
    (hS : S ⊆ P) (hD : D ⊆ P) (hprime : ∀ p ∈ P, p.Prime)
    (hroot : ∀ s ∈ S, s ∣ B) (hedge : ∀ d ∈ D, ∃ s ∈ S, d ∣ s+1)
    (heq : B*(∏ p ∈ P, (p+1)) = K*(∏ p ∈ P, p)) :
    (∏ d ∈ D, d)*(∏ s ∈ P \ S, (s+1)) ∣ K*(∏ s ∈ P \ S, s) := by
  obtain ⟨b, hb⟩ := prod_primes_dvd S B (fun s hs => hprime s (hS hs)) hroot
  have hdonor : ∀ d ∈ D, d ∣ ∏ s ∈ S, (s+1) := by
    intro d hd
    obtain ⟨s, hs, hds⟩ := hedge d hd
    exact hds.trans (Finset.dvd_prod_of_mem (fun t : ℕ => t+1) hs)
  obtain ⟨c, hc⟩ := prod_primes_dvd D _ (fun d hd => hprime d (hD hd)) hdonor
  have hpos : 0 < ∏ s ∈ S, s := Finset.prod_pos (fun s hs => (hprime s (hS hs)).pos)
  refine ⟨b*c, Nat.eq_of_mul_eq_mul_left hpos ?_⟩
  calc
    (∏ s ∈ S, s) * (K * ∏ s ∈ P \ S, s) =
        K * ((∏ s ∈ P \ S, s) * ∏ s ∈ S, s) := by ac_rfl
    _ = K * ∏ p ∈ P, p := by rw [Finset.prod_sdiff hS]
    _ = B * ∏ p ∈ P, (p+1) := heq.symm
    _ = ((∏ s ∈ S, s)*b) * ((∏ s ∈ P \ S, (s+1))*((∏ d ∈ D, d)*c)) := by
      rw [hb, ← hc, Finset.prod_sdiff hS]
    _ = (∏ s ∈ S, s) * (((∏ d ∈ D, d)*(∏ s ∈ P \ S, (s+1))) * (b*c)) := by ac_rfl

end OMA.CompositeLocks

end

section

/- Valuation bounds after reserving one copy of each donor prime. -/

namespace OMA.CompositeLocks
open Finset

theorem locked_ledger {Q D : Finset ℕ} {N : ℕ} (sub : D ⊆ Q)
    (pr : ∀ p ∈ Q, p.Prime ∧ 3 < p)
    (hd : (∏ d ∈ D, d)*(∏ s ∈ Q, (s+1)) ∣ 2^N*3^4*(∏ s ∈ Q, s)) :
    ((∑ s ∈ Q, (s+1).factorization 3) ≤ 4) ∧
    ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ s ∈ Q, (s+1).factorization r) ≤ if r ∈ Q \ D then 1 else 0 := by
  classical
  have qpos : 0 < ∏ p ∈ Q, p := prod_pos fun p hp => (pr p hp).1.pos
  have dpos : 0 < ∏ p ∈ D, p := prod_pos fun p hp => (pr p (sub hp)).1.pos
  have spos : 0 < ∏ p ∈ Q, (p+1) := prod_pos fun p _ => Nat.succ_pos p
  have raw := (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero dpos.ne' spos.ne')
    (Nat.mul_ne_zero (by positivity) qpos.ne')).mpr hd
  have count (T : Finset ℕ) (ts : T ⊆ Q) (r : ℕ) : (∏ p ∈ T, p).factorization r =
      if r ∈ T then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun p hp => (pr p (ts hp)).1.ne_zero)]
    calc
      _ = ∑ p ∈ T, (if p = r then 1 else 0) := by
        apply sum_congr rfl
        intro p hp
        rw [(pr p (ts hp)).1.factorization, Finsupp.single_apply]
      _ = _ := by simp
  have bound (r : ℕ) :
      (if r ∈ D then 1 else 0) + (∑ s ∈ Q, (s+1).factorization r) ≤
        ((if 2=r then N else 0) + (if 3=r then 4 else 0)) + (if r ∈ Q then 1 else 0) := by
    have h := raw r
    rw [Nat.factorization_mul dpos.ne' spos.ne', Finsupp.add_apply,
      Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p), count D sub,
      Nat.factorization_mul (by positivity) qpos.ne', Finsupp.add_apply,
      Nat.factorization_mul (pow_ne_zero _ (by decide)) (by decide), Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
      Finsupp.single_apply, Finsupp.single_apply, count Q Finset.Subset.rfl] at h
    exact h
  have h3 : 3 ∉ Q := fun hp => (Nat.lt_irrefl 3) (pr 3 hp).2
  constructor
  · have d3 : 3 ∉ D := fun h => h3 (sub h)
    simpa [h3,d3] using bound 3
  · intro r _ hr
    have n2 : 2 ≠ r := by omega
    have n3 : 3 ≠ r := by omega
    have h := bound r
    by_cases hd : r ∈ D
    · have hq := sub hd
      simp [hd,hq,n2,n3] at h ⊢
      omega
    · simpa [hd,n2,n3] using h

end OMA.CompositeLocks

end

section

/- The weight retained after removing up to three large primes from a stripped balance. -/

namespace OMA.CompositeLocks
open Finset

theorem locked_weight {a H : ℕ} {P S : Finset ℕ} (sub : S ⊆ P) (card : S.card ≤ 3)
    (large_root : ∀ t ∈ S, 8*(H+1) ≤ t) (large : 7 ≤ a) (hx : 8*(H+1) ≤ 2^a)
    (hH : 0 < H) (nonzero : ∀ p ∈ P, 0 < p)
    (balance : (2^a+1)*(∏ p ∈ P, (p+1)) = 2^(a-7)*243*(∏ p ∈ P, p)) :
    (243/128 : ℚ)*((H:ℚ)/(H+1)) ≤ (∏ p ∈ P \ S, (((p:ℚ)+1)/p)) ∧
      (∏ p ∈ P \ S, (((p:ℚ)+1)/p)) < (243/128 : ℚ) := by
  classical
  let f := fun p : ℕ => ((p:ℚ)+1)/p
  let g := fun p : ℕ => (p:ℚ)/(p+1)
  let D : ℚ := ∏ p ∈ P, (p:ℚ)
  let N : ℚ := ∏ p ∈ P, ((p:ℚ)+1)
  have dpos : 0 < D := prod_pos fun p hp => (by exact_mod_cast nonzero p hp)
  have x0 : 0 < (2:ℚ)^a := by positivity
  have double : (2:ℚ)^a = 128*(2:ℚ)^(a-7) := by
    conv_lhs => rw [show a=7+(a-7) by omega,pow_add]
    norm_num
  have eq : ((2:ℚ)^a+1)*N = (2:ℚ)^(a-7)*243*D := by
    have cast := congrArg (fun z : ℕ => (z:ℚ)) balance
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,Nat.cast_one,
      Nat.cast_ofNat,N,D] using cast
  have weight : (∏ p ∈ P, f p) = (243/128 : ℚ)*((2:ℚ)^a/((2:ℚ)^a+1)) := by
    dsimp [f]
    rw [prod_div_distrib]
    change N/D = _
    field_simp
    linear_combination 128*eq - 243*D*double
  have cancel : (∏ p ∈ P, f p)*(∏ p ∈ S, g p) = ∏ p ∈ P \ S, f p := by
    rw [← prod_sdiff (f := f) sub, mul_assoc, ← prod_mul_distrib]
    have factors : ∀ p ∈ S, f p*g p=1 := by
      intro p hp
      have pp : (0 : ℚ) < p := by exact_mod_cast nonzero p (sub hp)
      dsimp [f,g]
      field_simp
    rw [prod_eq_one factors,mul_one]
  let B := 8*((H:ℚ)+1)
  let b := B/(B+1)
  have Bpos : 0 < B := by dsimp [B]; positivity
  have bpos : 0 ≤ b := by dsimp [b]; positivity
  have b1 : b ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have mono {z : ℚ} (hz : B ≤ z) : b ≤ z/(z+1) := by
    dsimp [b]
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith
  have base : b ≤ (2:ℚ)^a/((2:ℚ)^a+1) := mono (by dsimp [B]; exact_mod_cast hx)
  have removed : b^3 ≤ ∏ p ∈ S, g p := calc
    b^3 ≤ b^S.card := pow_le_pow_of_le_one bpos b1 card
    _ = ∏ _p ∈ S, b := (prod_const _).symm
    _ ≤ ∏ p ∈ S, g p := Finset.prod_le_prod (fun _ _ => bpos)
      (fun p hp => mono (by dsimp [B]; exact_mod_cast large_root p hp))
  have four : (H:ℚ)/(H+1) ≤ b^4 := by
    dsimp [b,B]
    rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity),← sub_nonneg]
    ring_nf
    positivity
  change _ ≤ (∏ p ∈ P \ S, f p) ∧ (∏ p ∈ P \ S, f p) < _
  constructor
  · rw [← cancel,weight,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply four.trans
    rw [show b^4=b*b^3 by ring]
    exact mul_le_mul base removed (pow_nonneg bpos _) (by positivity)
  · have monoP : (∏ p ∈ P \ S, f p) ≤ ∏ p ∈ P, f p := by
      apply prod_le_prod_of_subset_of_one_le (sdiff_subset (s:=P) (t:=S))
        (fun p _ => by dsimp [f]; positivity)
      intro p hp _
      exact (one_le_div (by exact_mod_cast nonzero p hp)).mpr (by linarith)
    rw [weight] at monoP
    apply monoP.trans_lt
    have frac : (2:ℚ)^a/((2:ℚ)^a+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith

end OMA.CompositeLocks

end

section

/- Remove at most three binary seed primes. Their charged children stay in the
support, while their occurrences in the deleted successors reserve those
children against any later use. The three parents may coincide. -/

namespace OMA.CompositeLocks
open Finset

/-- Conditions on the support and its three reserved prime divisors. -/
structure LockedResidual (H : ℕ) (Q D : Finset ℕ) : Prop where
  allowed : ∀ p ∈ Q, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547}:Finset ℕ)
  marked : D ⊆ Q
  card : D.card = 3
  charged : ∀ d ∈ D, d%3=2
  unused : ∀ d ∈ D, ∀ p ∈ Q, ¬ d ∣ p+1
  ternary : (∑ p ∈ Q, (p+1).factorization 3) ≤ 4
  ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
    (∑ p ∈ Q, (p+1).factorization r) ≤ if r ∈ Q \ D then 1 else 0
  lower : (243/128 : ℚ)*((H:ℚ)/(H+1)) ≤ (∏ p ∈ Q, (((p:ℚ)+1)/p))
  upper : (∏ p ∈ Q, (((p:ℚ)+1)/p)) < (243/128 : ℚ)

theorem locked_support {a H : ℕ} {P : Finset ℕ}
    (hH : 0 < H) (large : 4*(H+1) ≤ a) (odd : Odd a)
    (pr : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547}:Finset ℕ))
    (balance : (2^a+1)*(∏ p ∈ P, (p+1)) = 2^(a-7)*243*(∏ p ∈ P, p))
    (roots : ∀ s ∈ P, s ∣ (2^a+1)/3 → s%3=1 ∧ 2*a+1 ≤ s)
    (many : 3 ≤ (P.filter (fun d => d%3=2 ∧
      ∃ s ∈ P, s.Prime ∧ s ∣ (2^a+1)/3 ∧ d ∣ s+1)).card) :
    ∃ S ⊆ P, S.card ≤ 3 ∧ ∃ D, LockedResidual H (P \ S) D := by
  classical
  obtain ⟨D,inside,count⟩ := Finset.exists_subset_card_eq many
  have donor (d : ℕ) (hd : d ∈ D) := Finset.mem_filter.mp (inside hd)
  have charge (d : ℕ) (hd : d ∈ D) : d%3=2 := (donor d hd).2.1
  have pick (d : ℕ) : ∃ s : ℕ, d ∈ D → s ∈ P ∧ s ∣ (2^a+1)/3 ∧ d ∣ s+1 := by
    by_cases hd : d ∈ D
    · obtain ⟨s,hs,_,dv,edge⟩ := (donor d hd).2.2
      exact ⟨s,fun _ => ⟨hs,dv,edge⟩⟩
    · exact ⟨0,fun h => (hd h).elim⟩
  choose f hf using pick
  let S := D.image f
  have seed (s : ℕ) (hs : s ∈ S) : s ∈ P ∧ s ∣ (2^a+1)/3 := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
    exact ⟨(hf d hd).1,(hf d hd).2.1⟩
  have sub : S ⊆ P := fun s hs => (seed s hs).1
  have nroot : S.card ≤ 3 := (Finset.card_image_le).trans count.le
  have keep : D ⊆ P \ S := by
    intro d hd
    refine mem_sdiff.mpr ⟨(donor d hd).1,?_⟩
    intro hs
    have one := (roots d (seed d hs).1 (seed d hs).2).1
    have two := charge d hd
    omega
  have dv3 : 3 ∣ 2^a+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
  have eq3 : 2^a+1 = 3*((2^a+1)/3) := (Nat.mul_div_cancel' dv3).symm
  have normal : ((2^a+1)/3)*(∏ p ∈ P, (p+1)) = (2^(a-7)*3^4)*(∏ p ∈ P,p) := by
    apply Nat.eq_of_mul_eq_mul_left (n:=3) (by decide)
    rw [eq3] at balance
    linear_combination balance
  have divides := locked_divisibility P S D ((2^a+1)/3) (2^(a-7)*3^4) sub
    (fun d hd => (donor d hd).1) (fun p hp => (pr p hp).1) (fun s hs => (seed s hs).2)
    (fun d hd => ⟨f d,mem_image_of_mem f hd,(hf d hd).2.2⟩) normal
  have allowed (p : ℕ) (hp : p ∈ P \ S) := pr p (mem_sdiff.mp hp).1
  obtain ⟨ternary,ledger⟩ := locked_ledger keep
    (fun p hp => ⟨(allowed p hp).1,(allowed p hp).2.1⟩) divides
  have unused (d : ℕ) (hd : d ∈ D) (p : ℕ) (hp : p ∈ P \ S) : ¬ d ∣ p+1 := by
    intro edge
    have dp := pr d (donor d hd).1
    have two := charge d hd
    have d5 : 5 ≤ d := by omega
    have val := ledger d dp.1 d5
    have none : d ∉ (P \ S) \ D := by simp [hd]
    rw [if_neg none] at val
    have pos : 0 < (p+1).factorization d := dp.1.factorization_pos_of_dvd (Nat.succ_ne_zero p) edge
    have le := Finset.single_le_sum (f:=fun p : ℕ => (p+1).factorization d) (fun _ _ => Nat.zero_le _) hp
    exact (not_lt_of_ge val) (pos.trans_le le)
  have root_size (s : ℕ) (hs : s ∈ S) : 8*(H+1) ≤ s := by
    have bs := (roots s (seed s hs).1 (seed s hs).2).2
    omega
  have pow_size : 8*(H+1) ≤ 2^a := by
    have before : a-1 < 2^(a-1) := Nat.lt_two_pow_self
    have eqpow : 2^a = 2^(a-1)*2 := by conv_lhs => rw [show a=a-1+1 by omega,pow_succ]
    omega
  obtain ⟨lo,hi⟩ := locked_weight (H:=H) sub nroot root_size (by omega : 7 ≤ a)
    pow_size hH (fun p hp => (pr p hp).1.pos) balance
  exact ⟨S,sub,nroot,D,⟨allowed,keep,count,charge,unused,ternary,ledger,lo,hi⟩⟩

end OMA.CompositeLocks

end

section

/- The finite search model for an arbitrary number of reserved prime labels. -/

namespace Search243.LockCheck.Family
open Finset OMA.CompositeLocks OMA.HeteroTail

/-- The arithmetic hypotheses of the reservation search for an arbitrary marked set. -/
structure Support (H : ℕ) (Q D : Finset ℕ) : Prop where
  allowed : ∀ p ∈ Q, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547}:Finset ℕ)
  marked : D ⊆ Q
  charged : ∀ d ∈ D, d%3=2
  unused : ∀ d ∈ D, ∀ p ∈ Q, ¬ d ∣ p+1
  ternary : (∑ p ∈ Q, (p+1).factorization 3) ≤ 4
  ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
    (∑ p ∈ Q, (p+1).factorization r) ≤ if r ∈ Q \ D then 1 else 0
  lower : (243/128 : ℚ)*((H:ℚ)/(H+1)) ≤ (∏ p ∈ Q, (((p:ℚ)+1)/p))
  upper : (∏ p ∈ Q, (((p:ℚ)+1)/p)) < (243/128 : ℚ)

private theorem ordinary_ledger {Q D : Finset ℕ} {H : ℕ} (res : Support H Q D)
    (r : ℕ) (pr : r.Prime) (five : 5 ≤ r) :
    (∑ q ∈ Q, (q+1).factorization r) ≤ if r ∈ Q then 1 else 0 := by
  apply (res.ledger r pr five).trans
  by_cases hq : r ∈ Q <;> by_cases hd : r ∈ D <;> simp [hq,hd]

private theorem charged_dvd {Q D : Finset ℕ} {H : ℕ} (res : Support H Q D)
    (d : ℕ) (hd : d ∈ D) : 3 ∣ d+1 := by have := res.charged d hd; omega

private theorem prefix_marks {Q D : Finset ℕ} {X Z : List ℕ} {N : ℕ}
    (sub : D ⊆ Q) (px : Prefix Q X N) (pz : Prefix D Z N) :
    Z.toFinset = D ∩ X.toFinset := by
  ext r
  simp only [List.mem_toFinset,mem_inter,px.2,pz.2]
  constructor
  · exact fun ⟨hd,lt⟩ => ⟨hd,sub hd,lt⟩
  · exact fun ⟨hd,_,lt⟩ => ⟨hd,lt⟩

private theorem free_mem {D : Finset ℕ} {X Z : List ℕ} {N : ℕ}
    (pz : Prefix D Z N) {r : ℕ} (ha : r ∈ avail X) (unmarked : r ∉ D) : r ∈ free X Z := by
  have nz : r ∉ Z := fun h => unmarked ((pz.2 r).mp h).1
  simp [free,ha,nz]

private theorem suffix_bound {Q D : Finset ℕ} {H : ℕ} {reject : ℕ → Bool}
    (res : Support H Q D) (accepted : ∀ p ∈ Q, reject p = false)
    (X Z : List ℕ) (N : ℕ) (n4 : 4 ≤ N) (px : Prefix Q X N) (pz : Prefix D Z N) :
    upper reject H D.card X Z N = false := by
  classical
  let V := Q \ X.toFinset
  let S := D \ X.toFinset
  let F := free X Z
  let m := D.card-Z.length
  let k := rem X-m
  let lo r := RootFloor.lookup (16*N) r (RootFloor.table reject N (16*N) 7 F k)
  have prime (q : ℕ) (hq : q ∈ Q) := (res.allowed q hq).1
  have incl : X.toFinset ⊆ Q := fun r h => ((px.2 r).mp (List.mem_toFinset.mp h)).1
  have sv : S ⊆ V := fun r h => mem_sdiff.mpr ⟨res.marked (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  have sc : S.card = m := MarkedWeights.pending_eq pz.1 (prefix_marks res.marked px pz)
  have total : (∑ p ∈ V, (p+1).factorization 3) ≤ rem X :=
    MarkedWeights.suffix_le px.1 incl res.ternary
  have spent : S.card ≤ ∑ p ∈ S, (p+1).factorization 3 := calc
    S.card = ∑ _ ∈ S, 1 := by simp
    _ ≤ _ := sum_le_sum fun p hp => Nat.prime_three.factorization_pos_of_dvd
      (Nat.succ_ne_zero p) (charged_dvd res p (mem_sdiff.mp hp).1)
  have sum_partition := Finset.sum_sdiff sv (f := fun p : ℕ => (p+1).factorization 3)
  have diff : V \ S = V \ D := by
    ext p
    simp only [V,S,mem_sdiff]
    tauto
  have rest : (∑ p ∈ V \ D, (p+1).factorization 3) ≤ k := by
    rw [← diff]
    dsimp only [k]
    omega
  have lower (p : ℕ) (hp : p ∈ V) : N ≤ p := by
    by_contra! lt
    obtain ⟨hq,hx⟩ := mem_sdiff.mp hp
    exact hx (List.mem_toFinset.mpr ((px.2 p).mpr ⟨hq,lt⟩))
  have floor4 (r : ℕ) : 4 ≤ lo r := n4.trans (RootFloor.floor_lo F (by omega))
  have htail := OMA.MarkedTail.bound V S F.toFinset N (rem X) lo n4
    (fun r _ => (show 2≤4 by decide).trans (floor4 r)) ((show 2≤4 by decide).trans (floor4 3)) (floor4 0)
    (fun q h => prime q (mem_sdiff.mp h).1) lower total (fun c pc five p hp dv => by
      obtain ⟨edge,uniq⟩ := ledger_frontier_child incl (ordinary_ledger res) pc five hp dv
      refine ⟨edge.imp_right (fun hav => List.mem_toFinset.mpr (free_mem pz (List.mem_toFinset.mp hav) ?_)),uniq⟩
      exact fun cd => res.unused c cd p (mem_sdiff.mp hp).1 dv)
    sv (fun p hp => charged_dvd res p (mem_sdiff.mp hp).1)
    (fun r hr p hp => res.unused r (mem_sdiff.mp hr).1 p (mem_sdiff.mp hp).1)
    (fun p hp ht => by
      rw [diff] at hp
      exact MarkedShape.floor prime n4 px (ordinary_ledger res) res.unused (fun _ => free_mem pz)
        rest hp (accepted p (mem_sdiff.mp (mem_sdiff.mp hp).1).1) (fun h => ht (mem_sdiff.mp h).1))
  rw [sc] at htail
  have nd : F.Nodup := (avail_nodup px.1).filter _
  have h := MarkedArithmetic.deficit_false prime px F nd lo floor4 n4 res.lower htail
  exact decide_eq_false h

/-- The checker's reservation target equals the cardinality of the marked set. -/
theorem model_of_support {H : ℕ} {Q D : Finset ℕ} {reject : ℕ → Bool}
    (res : Support H Q D) (accepted : ∀ p ∈ Q, reject p = false) :
    Model Q D reject H D.card := by
  classical
  have prime (p : ℕ) (hp : p ∈ Q) := (res.allowed p hp).1
  have excess := excess_of_upper prime res.upper
  refine ⟨res.marked,rfl,res.charged,accepted,excess,?_,metric_of_excess excess,?_,suffix_bound res accepted⟩
  · intro X Z N px pz
    have incl : X.toFinset ⊆ Q := fun r h => ((px.2 r).mp (List.mem_toFinset.mp h)).1
    have hm := MarkedWeights.pending_eq pz.1 (prefix_marks res.marked px pz)
    rw [← hm]
    exact MarkedWeights.pending_le px.1 incl res.ternary res.marked (charged_dvd res)
  · intro X Z N n4 px pz p hp low hi
    have incl : X.toFinset ⊆ Q := fun r h => ((px.2 r).mp (List.mem_toFinset.mp h)).1
    exact MarkedShape.scan prime n4 px (ordinary_ledger res) res.unused (fun _ => free_mem pz)
      (MarkedWeights.suffix_le px.1 incl res.ternary) hp low hi

/-- The established three-reservation residual as an instance of the family. -/
theorem model_of_locked {H : ℕ} {Q D : Finset ℕ} {reject : ℕ → Bool}
    (res : LockedResidual H Q D) (accepted : ∀ p ∈ Q, reject p = false) :
    Model Q D reject H 3 := by
  rw [← res.card]
  exact model_of_support ⟨res.allowed,res.marked,res.charged,res.unused,res.ternary,
    res.ledger,res.lower,res.upper⟩ accepted

end Search243.LockCheck.Family

end

section

/- Arithmetic interface for ruling out a support with one reserved prime. -/

namespace OMA.CompositeLocks
open Finset

def OneLockGap (H : ℕ) : Prop :=
  ∀ (Q D : Finset ℕ) (N : ℕ),
    (∀ p ∈ Q, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    D ⊆ Q → D.card = 1 → (∀ d ∈ D, d % 3 = 2) →
    (∏ d ∈ D, d) * (∏ p ∈ Q, (p+1)) ∣ 2^N * 81 * (∏ p ∈ Q, p) →
    (243/128 : ℚ) * ((H : ℚ)/(H+1)) ≤ (∏ p ∈ Q, (((p : ℚ)+1)/p)) →
    (∏ p ∈ Q, (((p : ℚ)+1)/p)) < (243/128 : ℚ) →
    False

/-- Every reserved label has already spent its only copy in the supplier balance. -/
theorem locked_labels_unused {D Q : Finset ℕ} (sub : D ⊆ Q)
    (pr : ∀ p ∈ Q, p.Prime ∧ 3 < p)
    (charged : ∀ d ∈ D, d%3 = 2)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ p ∈ Q, (p+1).factorization r) ≤ if r ∈ Q \ D then 1 else 0) :
    ∀ d ∈ D, ∀ p ∈ Q, ¬ d ∣ p+1 := by
  intro d hd p hp dvd
  obtain ⟨prime, large⟩ := pr d (sub hd)
  have mod := charged d hd
  have cap := ledger d prime (by omega)
  have zero : (∑ s ∈ Q, (s+1).factorization d) ≤ 0 := by simpa [hd] using cap
  have pos := prime.factorization_pos_of_dvd (Nat.succ_ne_zero p) dvd
  have le := Finset.single_le_sum (f := fun s : ℕ => (s+1).factorization d)
    (fun _ _ => Nat.zero_le _) hp
  exact (Nat.not_lt_zero _) (pos.trans_le (le.trans zero))

end OMA.CompositeLocks

end

section

/- Relate the two separate children to checker certificates with an exact charge. -/

namespace OMA.CompositeOneNumerical
open Finset Search243.LockCheck.Family

theorem support_of_divides {Q : Finset ℕ} {d N : ℕ}
    (allowed : ∀ p∈Q,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) (hd : d∈Q) (ch : d%3=2)
    (divides : d*(∏ p∈Q,(p+1)) ∣ 2^N*81*(∏ p∈Q,p))
    (lo : (243/128:ℚ)*((2^90:ℚ)/(2^90+1)) ≤ ∏ p∈Q, (((p:ℚ)+1)/p))
    (hi : (∏ p∈Q, (((p:ℚ)+1)/p)) < (243/128:ℚ)) : Support (2^90) Q {d} := by
  have sub : ({d}:Finset ℕ) ⊆ Q := singleton_subset_iff.mpr hd
  have prime (p : ℕ) (hp : p∈Q) := And.intro (allowed p hp).1 (allowed p hp).2.1
  have charge : ∀ r∈({d}:Finset ℕ),r%3=2 := by simpa using ch
  obtain ⟨budget,ledger⟩ := CompositeLocks.locked_ledger (N:=N) sub prime (by simpa using divides)
  exact ⟨allowed,sub,charge,CompositeLocks.locked_labels_unused sub prime charge ledger,
    budget,ledger,by exact_mod_cast lo,hi⟩

end OMA.CompositeOneNumerical

end

section

/- Exact ternary charges for a single reserved prime in a successor-product search. -/

namespace Search243.OneLock
open Finset OMA.HeteroTail LockCheck

private theorem weighted_tail (V D O : Finset ℕ) (N k : ℕ) (lo : ℕ → ℕ) (hN : 4≤N)
    (hlo : ∀ r∈O, 2≤lo r) (h3 : 2≤lo 3) (h0 : 4≤lo 0)
    (prime : ∀ p∈V, p.Prime) (ge : ∀ p∈V, N≤p)
    (ordinaryBudget : (∑ p∈V\D, (p+1).factorization 3) ≤ k)
    (child : ∀ c : ℕ, c.Prime → 5≤c → ∀ p∈V, c∣p+1 →
      (c∈V ∨ c∈O) ∧ ∀ r∈V, c∣r+1 → r=p)
    (sub : D⊆V)
    (unused : ∀ r∈D, ∀ p∈V, ¬r∣p+1)
    (heads : ∀ p∈V\D, top p∉V → lo (if top p=0 ∧ 3∣p+1 then 3 else top p) ≤ p) :
    (∏p∈V,(1+1/(p:ℚ))) ≤ (((N:ℚ)+1)/N)^D.card *
      ((∏r∈O, B (lo r)) * B (lo 3)^k * (((lo 0):ℚ)+1)/(((lo 0):ℚ)-3)) := by
  classical
  have rest := OMA.HeteroTail.bound (V\D) O N k lo hN hlo h3 h0
    (fun p hp => prime p (mem_sdiff.mp hp).1) (fun p hp => ge p (mem_sdiff.mp hp).1)
    ordinaryBudget (fun c pc lc p hp dv => by
      have pV := (mem_sdiff.mp hp).1
      obtain ⟨edge,unique⟩ := child c pc lc p pV dv
      refine ⟨edge.imp_left (fun cV => mem_sdiff.mpr ⟨cV,fun cD => unused c cD p pV dv⟩), ?_⟩
      exact fun r hr => unique r (mem_sdiff.mp hr).1) (fun p hp outside => by
        apply heads p hp
        intro tV
        have nz := (prime _ tV).ne_zero
        have dv := Nat.dvd_of_mem_primeFactors (mem_filter.mp (top_mem nz)).1
        exact outside (mem_sdiff.mpr ⟨tV,fun tD => unused _ tD p (mem_sdiff.mp hp).1 dv⟩))
  have npos : (0:ℚ)<N := by exact_mod_cast (by omega : 0<N)
  have marks : (∏p∈D,(1+1/(p:ℚ))) ≤ (((N:ℚ)+1)/N)^D.card := by
    rw [← prod_const]
    apply prod_le_prod (fun _ _ => by positivity)
    intro p hp
    have inv := one_div_le_one_div_of_le npos (by exact_mod_cast ge p (sub hp) : (N:ℚ)≤p)
    calc 1 + 1/(p:ℚ) ≤ 1 + 1/(N:ℚ) := by linarith
      _ = ((N:ℚ)+1)/N := by field_simp
  rw [← prod_sdiff sub (f:=fun p : ℕ => 1+1/(p:ℚ)), mul_comm _ (∏p∈D,(1+1/(p:ℚ)))]
  exact mul_le_mul marks rest (prod_nonneg fun _ _ => by positivity) (by positivity)

def reserve (j : ℕ) : List ℕ → ℕ
  | [] => j
  | _::_ => 0

def markCount : List ℕ → ℕ
  | [] => 1
  | _::_ => 0

def under (reject : ℕ → Bool) (H j : ℕ) (X Z : List ℕ) (N : ℕ) : Bool :=
  let F := free X Z
  let k := rem X - reserve j Z
  let m := markCount Z
  let rows := RootFloor.table reject N (16*N) 7 F k
  let lo r := RootFloor.lookup (16*N) r rows
  decide (128*(H+1)*num X*tailNumer (F.map lo) (lo 3) (lo 0) k*(N+1)^m <
    243*H*X.prod*tailDenom (F.map lo) (lo 3) (lo 0) k*N^m)

theorem ordinaryLedger {H d : ℕ} {Q : Finset ℕ} (res : Family.Support H Q {d})
    (r : ℕ) (pr : r.Prime) (five : 5 ≤ r) :
    (∑ q ∈ Q, (q+1).factorization r) ≤ if r ∈ Q then 1 else 0 := by
  apply (res.ledger r pr five).trans
  by_cases hq : r ∈ Q <;> by_cases hd : r=d <;> simp [hq,hd]

private theorem available {d N : ℕ} {X Z : List ℕ} (pz : Prefix {d} Z N)
    {r : ℕ} (hr : r ∈ avail X) (nd : r ∉ ({d}:Finset ℕ)) : r ∈ free X Z := by
  have nz : r ∉ Z := fun h => nd ((pz.2 r).mp h).1
  simp [free,hr,nz]

theorem chargeData {Q : Finset ℕ} {H d j N : ℕ} {X Z : List ℕ}
    (res : Family.Support H Q {d}) (cd : (d+1).factorization 3=j)
    (px : Prefix Q X N) (pz : Prefix {d} Z N) :
    let V := Q \ X.toFinset
    let S := ({d} : Finset ℕ) \ X.toFinset
    S.card = markCount Z ∧ reserve j Z ≤ rem X ∧
      (∑ p ∈ V \ {d}, (p+1).factorization 3) ≤ rem X - reserve j Z := by
  classical
  dsimp only
  have memd : d ∈ Q := res.marked (mem_singleton_self d)
  have sub : X.toFinset ⊆ Q := fun p hp => ((px.2 p).mp (List.mem_toFinset.mp hp)).1
  have total := MarkedWeights.suffix_le px.1 sub res.ternary
  change (∑ p ∈ Q \ X.toFinset, (p+1).factorization 3) ≤ rem X at total
  have iffX : d ∈ X.toFinset ↔ d ∈ Z := by simp [px.2,pz.2,memd]
  cases Z with
  | nil =>
    have out : d ∉ X.toFinset := fun h => List.not_mem_nil (iffX.mp h)
    have sv : ({d} : Finset ℕ) ⊆ Q \ X.toFinset := by
      simpa only [singleton_subset_iff] using mem_sdiff.mpr ⟨memd,out⟩
    have part := Finset.sum_sdiff sv (f := fun p : ℕ => (p+1).factorization 3)
    simp only [sum_singleton,cd] at part
    have eq : ({d}:Finset ℕ) \ X.toFinset = {d} := by ext r; by_cases hr : r=d <;> simp_all
    rw [eq,card_singleton]
    exact ⟨rfl,by change j ≤ rem X; omega,by change _ ≤ rem X-j; omega⟩
  | cons z zs =>
    have zmem := ((pz.2 z).mp (by simp)).1
    have eqz : z=d := Finset.mem_singleton.mp zmem
    have dx : d ∈ X.toFinset := iffX.mpr (by simp [eqz])
    have ee : ({d}:Finset ℕ) \ X.toFinset = ∅ :=
      sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr dx)
    have subV : (Q \ X.toFinset) \ {d} ⊆ Q \ X.toFinset := sdiff_subset
    refine ⟨by simp [ee,markCount],Nat.zero_le _,?_⟩
    simpa only [reserve,Nat.sub_zero] using
      (sum_le_sum_of_subset_of_nonneg subV (f:=fun p:ℕ => (p+1).factorization 3) (by simp)).trans total

theorem under_false {H d j : ℕ} {Q : Finset ℕ} {reject : ℕ → Bool}
    (res : Family.Support H Q {d}) (cd : (d+1).factorization 3=j)
    (accepted : ∀ p ∈ Q, reject p = false)
    {X Z : List ℕ} {N : ℕ} (n4 : 4 ≤ N) (px : Prefix Q X N) (pz : Prefix {d} Z N) :
    under reject H j X Z N = false := by
  classical
  let V := Q \ X.toFinset
  let S := ({d}:Finset ℕ) \ X.toFinset
  let F := free X Z
  let k := rem X-reserve j Z
  let lo t := RootFloor.lookup (16*N) t (RootFloor.table reject N (16*N) 7 F k)
  have prime (q : ℕ) (hq : q ∈ Q) := (res.allowed q hq).1
  have sub : X.toFinset ⊆ Q := fun r h => ((px.2 r).mp (List.mem_toFinset.mp h)).1
  have sv : S ⊆ V := fun r h => mem_sdiff.mpr ⟨res.marked (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  obtain ⟨sc,_,ordinary⟩ := chargeData res cd px pz
  have diff : V \ S = V \ {d} := by ext p; simp only [V,S,mem_sdiff]; tauto
  have budget : (∑ p ∈ V \ S, (p+1).factorization 3) ≤ k := diff ▸ ordinary
  have lower (p : ℕ) (hp : p ∈ V) : N ≤ p := by
    by_contra! lt
    obtain ⟨hq,hx⟩ := mem_sdiff.mp hp
    exact hx (List.mem_toFinset.mpr ((px.2 p).mpr ⟨hq,lt⟩))
  have floor4 (r : ℕ) : 4 ≤ lo r := n4.trans (RootFloor.floor_lo F (by omega))
  have htail := weighted_tail V S F.toFinset N k lo n4
    (fun r _ => (show 2≤4 by decide).trans (floor4 r)) ((show 2≤4 by decide).trans (floor4 3)) (floor4 0)
    (fun q h => prime q (mem_sdiff.mp h).1) lower budget (fun c pc five p hp dv => by
      obtain ⟨edge,uniq⟩ := ledger_frontier_child sub (ordinaryLedger res) pc five hp dv
      refine ⟨edge.imp_right (fun hav => List.mem_toFinset.mpr (available pz (List.mem_toFinset.mp hav) ?_)),uniq⟩
      exact fun dc => res.unused c dc p (mem_sdiff.mp hp).1 dv)
    sv (fun r hr p hp => res.unused r (mem_sdiff.mp hr).1 p (mem_sdiff.mp hp).1)
    (fun p hp ht => by
      rw [diff] at hp
      exact MarkedShape.floor prime n4 px (ordinaryLedger res) res.unused (fun _ => available pz)
        ordinary hp (accepted p (mem_sdiff.mp (mem_sdiff.mp hp).1).1) (fun h => ht (mem_sdiff.mp h).1))
  change S.card = markCount Z at sc
  rw [sc] at htail
  have nd : F.Nodup := (avail_nodup px.1).filter _
  exact decide_eq_false (MarkedArithmetic.deficit_false prime px F nd lo floor4 n4 res.lower htail)

end Search243.OneLock

end

section

/- Conservative jumps and complete case splits for a single prime of fixed ternary charge. -/

namespace Search243.OneLock
open Finset LockCheck

def ordinary (j : ℕ) (X Z : List ℕ) (p : ℕ) : Bool :=
  decide (valCost p ≤ rem X - reserve j Z)

def marked (j : ℕ) (Z : List ℕ) (p : ℕ) : Bool :=
  Z.isEmpty && (valCost p == j)

def next (reject : ℕ → Bool) (j : ℕ) (X Z : List ℕ) (N : ℕ) : ℕ :=
  firstAllowed (fun p => reject p || !(ordinary j X Z p || marked j Z p))
    N (2*N-1) (raw N (rem X) (free X Z))

theorem valCost_eq {Q : Finset ℕ} {H d p : ℕ} (res : Family.Support H Q {d}) (hp : p ∈ Q) :
    valCost p = (p+1).factorization 3 := by
  have e := MarkedWeights.prefix_sum (X:=[p]) (by simp) (Q:=Q) (by simpa using hp) res.ternary
  change MarkedWeights.valCost4 p = _
  simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    List.toFinset_cons,List.toFinset_nil,insert_empty_eq,sum_singleton] using e

theorem mark_ok {Q : Finset ℕ} {H d j N : ℕ} {Z : List ℕ} (res : Family.Support H Q {d})
    (cost : (d+1).factorization 3 = j) (pz : Prefix {d} Z N) (nd : N ≤ d) :
    marked j Z d = true := by
  have cv := valCost_eq res (res.marked (mem_singleton_self d))
  cases Z with
  | nil => simp [marked,cv,cost]
  | cons r rs =>
    have hh := (pz.2 r).mp (by simp)
    have er := mem_singleton.mp hh.1
    omega

theorem ordinary_ok {Q : Finset ℕ} {H d j p N : ℕ} {X Z : List ℕ}
    (res : Family.Support H Q {d}) (cost : (d+1).factorization 3 = j)
    (px : Prefix Q X N) (pz : Prefix {d} Z N) (pq : p ∈ Q)
    (np : N ≤ p) (pd : p ≠ d) : ordinary j X Z p = true := by
  have outside : p ∉ X.toFinset := fun hx => np.not_gt ((px.2 _).mp (List.mem_toFinset.mp hx)).2
  have ps : p ∈ (Q \ X.toFinset) \ ({d}:Finset ℕ) :=
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨pq,outside⟩, by simpa using pd⟩
  have h := (Finset.single_le_sum (f:=fun r:ℕ => (r+1).factorization 3)
    (fun _ _ => Nat.zero_le _) ps).trans (chargeData res cost px pz).2.2
  simpa [ordinary,valCost_eq res pq] using h

theorem next_prefix {Q : Finset ℕ} {H d j N : ℕ} {X Z : List ℕ} {reject : ℕ → Bool}
    (res : Family.Support H Q {d}) (cost : (d+1).factorization 3 = j)
    (accepted : ∀ p∈Q,reject p=false) (n4 : 4≤N) (px : Prefix Q X N) (pz : Prefix {d} Z N) :
    N ≤ next reject j X Z N ∧ Prefix Q X (next reject j X Z N) := by
  classical
  let discard := fun p => reject p || !(ordinary j X Z p || marked j Z p)
  have bb := firstAllowed_bounds discard (N:=N) (stop:=2*N-1) (by omega) (raw N (rem X) (free X Z))
  change N ≤ next reject j X Z N ∧ next reject j X Z N ≤ 2*N-1 at bb
  refine ⟨bb.1,px.1,?_⟩
  intro p
  rw [px.2]
  constructor
  · exact fun ⟨pq,lo⟩ => ⟨pq,lo.trans_le bb.1⟩
  rintro ⟨pq,lt⟩
  refine ⟨pq,?_⟩
  by_contra! np
  have hit := (Family.model_of_support res accepted).scan X Z N n4 px pz p pq np (lt.trans_le bb.2)
  have eligible : discard p = false := by
    by_cases pd : p=d
    · subst p
      simp [discard,accepted d pq,mark_ok res cost pz np]
    · simp [discard,accepted p pq,ordinary_ok res cost px pz pq np pd]
  exact lt.not_ge (firstAllowed_le hit np eligible)

/-- Every representation of a search state may implement the same four tests and
three transitions. The semantic proof need not store lists in the evaluator. -/
structure Ops (A : Type) where
  dead : A → Bool
  floor : A → ℕ → ℕ
  cut : A → ℕ → Bool
  jump : A → ℕ → ℕ
  ordinary : A → ℕ → Bool
  mark : A → ℕ → Bool
  take : A → ℕ → Bool → A

def run {A : Type} (ops : Ops A) : ℕ → A → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, s, n =>
    if ops.dead s then true else
    let L := ops.floor s n
    if ops.cut s L then true else
    let M := ops.jump s L
    if L<M then run ops fuel s M else
    (!ops.mark s L || run ops fuel (ops.take s L true) (L+1)) &&
      ((!ops.ordinary s L || run ops fuel (ops.take s L false) (L+1)) &&
        run ops fuel s (L+1))

structure Valid {A : Type} (ops : Ops A) (d : ℕ) (Q : Finset ℕ) (holds : A → ℕ → Prop) : Prop where
  dead : ∀ s n, holds s n → ops.dead s = false
  floor : ∀ s n, holds s n → holds s (ops.floor s n)
  cut : ∀ s n, holds s n → ops.cut s n = false
  jump : ∀ s n, holds s n → holds s (ops.jump s n)
  marked : ∀ s n, holds s n → n=d → ops.mark s n=true ∧ holds (ops.take s n true) (n+1)
  ordinary : ∀ s n, holds s n → n≠d → n∈Q → ops.ordinary s n=true ∧ holds (ops.take s n false) (n+1)
  absent : ∀ s n, holds s n → n∉Q → holds s (n+1)

theorem run_sound {A : Type} {ops : Ops A} {d : ℕ} {Q : Finset ℕ} {holds : A → ℕ → Prop}
    (rules : Valid ops d Q holds) (fuel : ℕ) (s : A) (n : ℕ)
    (h : holds s n) (check : run ops fuel s n = true) : False := by
  induction fuel generalizing s n with
  | zero => simp [run] at check
  | succ f ih =>
    let L := ops.floor s n
    have hl := rules.floor s n h
    simp only [run,rules.dead s n h,rules.cut s _ hl,Bool.false_eq_true,if_false] at check
    split at check
    · exact ih _ _ (rules.jump _ _ hl) check
    · obtain ⟨locked,ord,excluded⟩ := (show _ ∧ _ ∧ _ by simpa only [Bool.and_eq_true] using check)
      by_cases eq : L=d
      · obtain ⟨v,w⟩ := rules.marked s L hl eq
        dsimp only [L] at v
        exact ih _ _ w (by simpa [v] using locked)
      by_cases mem : L∈Q
      · obtain ⟨v,w⟩ := rules.ordinary s L hl eq mem
        dsimp only [L] at v
        exact ih _ _ w (by simpa [v] using ord)
      · exact ih _ _ (rules.absent _ _ hl mem) excluded

end Search243.OneLock

end

section

/- An interface between a compressed search state and the prime-set and marked-set prefixes. -/

namespace Search243.OneLock
open Finset LockCheck

def baseOps (reject : ℕ → Bool) (H j : ℕ) : Ops (List ℕ × List ℕ) where
  dead := fun ⟨X,Z⟩ => decide (243*X.prod ≤ 128*num X ∨ rem X < reserve j Z)
  floor := fun ⟨X,_⟩ N => metricFloor X N
  cut := fun ⟨X,Z⟩ N => under reject H j X Z N
  jump := fun ⟨X,Z⟩ N => next reject j X Z N
  ordinary := fun ⟨X,Z⟩ p => OneLock.ordinary j X Z p
  mark := fun ⟨_,Z⟩ p => OneLock.marked j Z p
  take := fun ⟨X,Z⟩ p b => (p::X, if b then p::Z else Z)

structure Agrees {A : Type} (ops : Ops A) (pack : List ℕ → List ℕ → A)
    (reject : ℕ → Bool) (H j : ℕ) : Prop where
  dead : ∀ X Z, ops.dead (pack X Z) = (baseOps reject H j).dead (X,Z)
  floor : ∀ X Z N, ops.floor (pack X Z) N = metricFloor X N
  cut : ∀ X Z N, 4 ≤ N → (∀ p ∈ X, p.Prime ∧ 3 < p) →
    X.Pairwise (· > ·) → ops.cut (pack X Z) N = true → under reject H j X Z N = true
  jump : ∀ X Z N, 4 ≤ N → (∀ p ∈ X, p.Prime ∧ 3 < p) →
    X.Pairwise (· > ·) → N ≤ ops.jump (pack X Z) N ∧ ops.jump (pack X Z) N ≤ next reject j X Z N
  ordinary : ∀ X Z p, ops.ordinary (pack X Z) p = OneLock.ordinary j X Z p
  mark : ∀ X Z p, ops.mark (pack X Z) p = OneLock.marked j Z p
  take : ∀ {Q D : Finset ℕ} X Z p b, (∀ q∈Q,q.Prime) → 4 ≤ p →
    Prefix Q X p → Prefix D Z p → p∈Q →
    ops.take (pack X Z) p b = pack (p::X) (if b then p::Z else Z)

theorem base_agrees (reject : ℕ → Bool) (H j : ℕ) :
    Agrees (baseOps reject H j) (fun X Z => (X,Z)) reject H j := by
  refine ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ _ _ _ h => h,?_,
    fun _ _ _ => rfl,fun _ _ _ => rfl,fun {_ _} _ _ _ _ _ _ _ _ _ => rfl⟩
  intro X Z N n4 _ _
  exact ⟨(firstAllowed_bounds _ (show N ≤ 2*N-1 by omega) _).1,le_rfl⟩

def Represents {A : Type} (pack : List ℕ → List ℕ → A) (Q : Finset ℕ) (d : ℕ)
    (s : A) (N : ℕ) : Prop :=
  4 ≤ N ∧ ∃ X Z, s = pack X Z ∧ Prefix Q X N ∧ Prefix {d} Z N ∧ X.Pairwise (· > ·)

theorem validOfAgrees {A : Type} {ops : Ops A} {pack} {Q : Finset ℕ} {H d j : ℕ}
    {reject : ℕ → Bool} (res : Family.Support H Q {d}) (cd : (d+1).factorization 3=j)
    (accepted : ∀ p∈Q,reject p=false) (agreement : Agrees ops pack reject H j) :
    Valid ops d Q (Represents pack Q d) := by
  let model := Family.model_of_support res accepted
  have allowed {X N} (px : Prefix Q X N) (p) (hp : p∈X) :
      p.Prime ∧ 3<p := ⟨(res.allowed p ((px.2 p).mp hp).1).1,(res.allowed p ((px.2 p).mp hp).1).2.1⟩
  have prime (p) (hp : p∈Q) := (res.allowed p hp).1
  constructor
  · rintro _ N ⟨_,X,Z,rfl,px,pz,_⟩
    rw [agreement.dead]
    change decide (_ ∨ _) = false
    have exc := model.excess _ _ px
    have budget := (chargeData res cd px pz).2.1
    exact decide_eq_false (by omega)
  · rintro _ N ⟨n4,X,Z,rfl,px,pz,sorted⟩
    rw [agreement.floor]
    have le : N ≤ metricFloor X N := Nat.le_max_left ..
    have xp := model.metric X N px
    exact ⟨n4.trans le,X,Z,rfl,xp,advance_sub res.marked le px pz xp,sorted⟩
  · rintro _ N ⟨n4,X,Z,rfl,px,pz,sorted⟩
    apply Bool.eq_false_iff.mpr
    intro ok
    have h := agreement.cut X Z N n4 (allowed px) sorted ok
    rw [under_false res cd accepted n4 px pz] at h
    contradiction
  · rintro _ N ⟨n4,X,Z,rfl,px,pz,sorted⟩
    obtain ⟨le,up⟩ := agreement.jump X Z N n4 (allowed px) sorted
    obtain ⟨_,big⟩ := next_prefix res cd accepted n4 px pz
    have xp : Prefix Q X (ops.jump (pack X Z) N) := by
      refine ⟨px.1,fun p => ?_⟩
      constructor
      · exact fun hp => ⟨((px.2 _).mp hp).1,((px.2 _).mp hp).2.trans_le le⟩
      · exact fun ⟨hp,lt⟩ => (big.2 p).mpr ⟨hp,lt.trans_le up⟩
    exact ⟨n4.trans le,X,Z,rfl,xp,advance_sub res.marked le px pz xp,sorted⟩
  · rintro _ N ⟨n4,X,Z,rfl,px,pz,sorted⟩ eq
    subst N
    have dQ : d∈Q := res.marked (mem_singleton_self d)
    refine ⟨(agreement.mark ..).trans (mark_ok res cd pz le_rfl),by omega,d::X,d::Z,?_,
      prefix_include px dQ,prefix_include pz (mem_singleton_self d),?_⟩
    · exact agreement.take X Z d true prime n4 px pz dQ
    · exact List.pairwise_cons.mpr ⟨fun p hp => ((px.2 _).mp hp).2,sorted⟩
  · rintro _ N ⟨n4,X,Z,rfl,px,pz,sorted⟩ nd nq
    have dm : N ∉ ({d}:Finset ℕ) := by simpa using nd
    refine ⟨(agreement.ordinary ..).trans (ordinary_ok res cd px pz nq le_rfl nd),
      by omega,N::X,Z,?_,prefix_include px nq,prefix_exclude pz dm,?_⟩
    · exact agreement.take X Z N false prime n4 px pz nq
    · exact List.pairwise_cons.mpr ⟨fun p hp => ((px.2 _).mp hp).2,sorted⟩
  · rintro _ N ⟨n4,X,Z,rfl,px,pz,sorted⟩ nq
    exact ⟨by omega,X,Z,rfl,prefix_exclude px nq,prefix_exclude pz (fun md => nq (res.marked md)),sorted⟩

theorem closeRoot {A : Type} {ops : Ops A} {pack} {H d j : ℕ} {Q : Finset ℕ}
    {reject : ℕ → Bool} (agreement : Agrees ops pack reject H j)
    (res : Family.Support H Q {d}) (cd : (d+1).factorization 3=j)
    (accepted : ∀ p∈Q,reject p=false) (fuel : ℕ) (ok : run ops fuel (pack [] []) 5 = true) : False := by
  have init (S : Finset ℕ) (sub : S⊆Q) : Prefix S [] 5 := by
    refine ⟨List.nodup_nil,fun p => ?_⟩
    simp only [List.not_mem_nil,false_iff,not_and]
    intro ps lt
    have pr := res.allowed p (sub ps)
    have ne : p≠4 := fun hp => (by decide : ¬Nat.Prime 4) (hp ▸ pr.1)
    omega
  exact run_sound (validOfAgrees res cd accepted agreement) fuel _ 5
    ⟨by decide,[],[],rfl,init Q (fun _ h => h),init {d} res.marked,List.Pairwise.nil⟩ ok

end Search243.OneLock

end

section

/- An untrusted compact search tape. The cursor may use any encoding and
may omit bits when an inexpensive rule already predicts the next instruction. -/

namespace Search243.OneLock

inductive Step where
  | upper | advance | split

def branches {A : Type} (ops : Ops A) (call : A → ℕ → ℕ → ℕ) (s : A) (N i : ℕ) : ℕ :=
  let a := if ops.mark s N then call (ops.take s N true) (N+1) i else i
  if a=0 then 0 else
  let b := if ops.ordinary s N then call (ops.take s N false) (N+1) a else a
  if b=0 then 0 else call s (N+1) b

def tape {A : Type} (ops : Ops A) (select : A → ℕ → ℕ → Step × ℕ) :
    ℕ → A → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | f+1, s, n, i =>
    let L := ops.floor s n
    let (step,k) := select s L i
    match step with
    | .upper => if ops.dead s || ops.cut s L then k else 0
    | .advance =>
      let M := ops.jump s L
      if L<M then tape ops select f s M k else branches ops (tape ops select f) s L k
    | .split => branches ops (tape ops select f) s L k

private theorem branches_sound {A : Type} {ops : Ops A} {d : ℕ} {Q : Finset ℕ}
    {holds : A → ℕ → Prop} (rules : Valid ops d Q holds)
    {call : A → ℕ → ℕ → ℕ} (ih : ∀ s n i, holds s n → call s n i ≠ 0 → False)
    (s : A) (n i : ℕ) (h : holds s n) (ok : branches ops call s n i ≠ 0) : False := by
  let a := if ops.mark s n then call (ops.take s n true) (n+1) i else i
  let b := if ops.ordinary s n then call (ops.take s n false) (n+1) a else a
  change (if a=0 then 0 else if b=0 then 0 else call s (n+1) b) ≠ 0 at ok
  by_cases az : a=0
  · exact ok (if_pos az)
  rw [if_neg az] at ok
  by_cases bz : b=0
  · exact ok (if_pos bz)
  rw [if_neg bz] at ok
  by_cases pd : n=d
  · obtain ⟨test,hp⟩ := rules.marked s n h pd
    exact ih _ _ _ hp (by simpa [a,test] using az)
  by_cases pq : n∈Q
  · obtain ⟨test,hp⟩ := rules.ordinary s n h pd pq
    exact ih _ _ _ hp (by simpa [b,test] using bz)
  · exact ih _ _ _ (rules.absent s n h pq) ok

theorem tape_sound {A : Type} {ops : Ops A} {d : ℕ} {Q : Finset ℕ}
    {holds : A → ℕ → Prop} (rules : Valid ops d Q holds) (select : A → ℕ → ℕ → Step × ℕ)
    (fuel : ℕ) (s : A) (n i : ℕ) (h : holds s n)
    (ok : tape ops select fuel s n i ≠ 0) : False := by
  induction fuel generalizing s n i with
  | zero => exact ok rfl
  | succ f ih =>
    let L := ops.floor s n
    have hl := rules.floor s n h
    generalize hz : select s L i = z
    rcases z with ⟨step,k⟩
    simp only [tape, ← show L = ops.floor s n from rfl,hz] at ok
    cases step with
    | upper =>
      simp [rules.dead s n h,rules.cut s L hl] at ok
    | advance =>
      by_cases more : L < ops.jump s L
      · exact ih _ _ _ (rules.jump s L hl) (by simpa only [more,if_true] using ok)
      · exact branches_sound rules ih _ _ _ hl (by simpa only [more,if_false] using ok)
    | split => exact branches_sound rules ih _ _ _ hl ok

end Search243.OneLock

end

section

/- Cached prefix arithmetic and free labels for a search with one reserved prime. -/

namespace Search243.OneCache
open Finset

structure State where
  num : ℕ
  den : ℕ
  free : List ℕ
  remaining : ℕ
  pending : Bool
  deriving DecidableEq, Repr

def fromPrefix (X Z : List ℕ) : State :=
  ⟨128*num X,243*X.prod,LockCheck.free X Z,LockCheck.rem X,Z.isEmpty⟩

def insert (s : State) (p : ℕ) (marked : Bool) : State :=
  let free := s.free.filter (fun r => (p+1)%r != 0)
  ⟨(p+1)*s.num,p*s.den,if marked then free else p::free,
   s.remaining-LockCheck.valCost p,if marked then false else s.pending⟩

def metric (s : State) (N : ℕ) : ℕ := max N (s.num/(s.den-s.num)+1)

def excess (s : State) : Bool := decide (s.den ≤ s.num)

def reservedCost (s : State) (j : ℕ) : ℕ := if s.pending then j else 0

def depleted (s : State) (j : ℕ) : Bool := decide (s.remaining < reservedCost s j)

def under (reject : ℕ → Bool) (H j : ℕ) (s : State) (N : ℕ) : Bool :=
  let k := s.remaining-reservedCost s j
  let m := if s.pending then 1 else 0
  let rows := RootFloor.table reject N (16*N) 7 s.free k
  let lo r := RootFloor.lookup (16*N) r rows
  decide (s.num*(H+1)*tailNumer (s.free.map lo) (lo 3) (lo 0) k*(N+1)^m <
    s.den*H*tailDenom (s.free.map lo) (lo 3) (lo 0) k*N^m)

theorem metric_eq (X Z : List ℕ) (N : ℕ) : metric (fromPrefix X Z) N = metricFloor X N := rfl

theorem excess_eq (X Z : List ℕ) : excess (fromPrefix X Z) = decide (243*X.prod ≤ 128*num X) := rfl

theorem reservedCost_eq (X Z : List ℕ) (j : ℕ) :
    reservedCost (fromPrefix X Z) j = OneLock.reserve j Z := by cases Z <;> rfl

theorem depleted_eq (X Z : List ℕ) (j : ℕ) :
    depleted (fromPrefix X Z) j = decide (LockCheck.rem X < OneLock.reserve j Z) := by
  cases Z <;> rfl

theorem under_eq (reject : ℕ → Bool) (H j : ℕ) (X Z : List ℕ) (N : ℕ) :
    under reject H j (fromPrefix X Z) N = OneLock.under reject H j X Z N := by
  cases Z <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [under,OneLock.under,fromPrefix,reservedCost,OneLock.reserve,OneLock.markCount,
      List.isEmpty_nil,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq] <;>
    rw [Nat.mul_right_comm 128 (num X) (H+1), Nat.mul_right_comm 243 X.prod H] <;>
    exact ⟨fun h => decide_eq_true h,fun h => of_decide_eq_true h⟩

private theorem avail_insert {Q : Finset ℕ} {X : List ℕ} {p : ℕ}
    (prime : ∀ q∈Q, q.Prime) (p4 : 4 ≤ p) (px : Prefix Q X p) (hp : p ∈ Q) :
    avail (p::X) = p :: (avail X).filter (fun r => (p+1)%r != 0) := by
  have po := (prime p hp).odd_of_ne_two (by omega)
  have earlier : X.all (fun q => (q+1)%p != 0) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    have ⟨qQ,lt⟩ := (px.2 q).mp hq
    have notPrev : q ≠ p-1 := by
      by_cases h2 : q=2
      · omega
      obtain ⟨a,ha⟩ := (prime q qQ).odd_of_ne_two h2
      obtain ⟨b,hb⟩ := po
      omega
    rw [Nat.mod_eq_of_lt (show q+1<p by omega)]
    simp
  have one : (p+1)%p=1 := by rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  simp [avail,List.all_cons,earlier,one,List.filter_filter]

private theorem marked_free {Q : Finset ℕ} {X Z : List ℕ} {p : ℕ}
    (prime : ∀ q∈Q, q.Prime) (p4 : 4 ≤ p) (px : Prefix Q X p) (hp : p ∈ Q) :
    LockCheck.free (p::X) (p::Z) = (LockCheck.free X Z).filter (fun r => (p+1)%r != 0) := by
  let keep := fun r : ℕ => (p+1)%r != 0
  calc
    LockCheck.free (p::X) (p::Z) = ((avail X).filter keep).filter (fun r => !(p::Z).contains r) := by
      simp [LockCheck.free,avail_insert prime p4 px hp,keep]
    _ = ((avail X).filter keep).filter (fun r => !Z.contains r) := by
      apply List.filter_congr
      intro r hr
      have rx : r ∈ X := (List.mem_filter.mp (List.mem_filter.mp hr).1).1
      have ne : r ≠ p := ne_of_lt ((px.2 r).mp rx).2
      simp [ne]
    _ = _ := by simp [LockCheck.free,keep,List.filter_filter,Bool.and_comm]

private theorem ordinary_free {Q : Finset ℕ} {X Z : List ℕ} {p : ℕ}
    (prime : ∀ q∈Q, q.Prime) (p4 : 4 ≤ p) (px : Prefix Q X p) (hp : p ∈ Q) (no : p ∉ Z) :
    LockCheck.free (p::X) Z = p :: (LockCheck.free X Z).filter (fun r => (p+1)%r != 0) := by
  simp [LockCheck.free,avail_insert prime p4 px hp,no,List.filter_filter,Bool.and_comm]

private theorem rem_insert (X : List ℕ) (p : ℕ) :
    LockCheck.rem (p::X) = LockCheck.rem X-LockCheck.valCost p := by
  simp only [LockCheck.rem,List.map_cons,List.sum_cons]
  omega

theorem insert_marked {Q : Finset ℕ} {X Z : List ℕ} {p : ℕ}
    (prime : ∀ q∈Q, q.Prime) (p4 : 4 ≤ p) (px : Prefix Q X p) (hp : p ∈ Q) :
    insert (fromPrefix X Z) p true = fromPrefix (p::X) (p::Z) := by
  simp only [insert,fromPrefix,marked_free prime p4 px hp,rem_insert,num,List.map_cons,
    List.prod_cons,List.isEmpty_cons,if_true]
  congr 1 <;> ac_rfl

theorem insert_ordinary {Q D : Finset ℕ} {X Z : List ℕ} {p : ℕ}
    (prime : ∀ q∈Q, q.Prime) (p4 : 4 ≤ p) (px : Prefix Q X p) (pz : Prefix D Z p) (hp : p ∈ Q) :
    insert (fromPrefix X Z) p false = fromPrefix (p::X) Z := by
  have no : p ∉ Z := fun h => (Nat.lt_irrefl p) ((pz.2 p).mp h).2
  simp only [insert,fromPrefix,ordinary_free prime p4 px hp no,rem_insert,num,List.map_cons,
    List.prod_cons,Bool.false_eq_true,↓reduceIte]
  congr 1 <;> ac_rfl

end Search243.OneCache

end

section

/- Evaluate the first doubling above the bound with a quotient and one binary shift. -/

namespace Search243

def fastDouble (N b : ℕ) : ℕ :=
  if N < b then b else b <<< ((N / b).log2 + 1)

theorem firstDouble_fast (N b : ℕ) :
    firstDouble (N+1) (2*N).log2 b = fastDouble N b := by
  by_cases hb : N < b
  · rw [fastDouble, if_pos hb]
    cases (2*N).log2 <;> simp [firstDouble, show N+1 ≤ b by omega]
  rw [fastDouble, if_neg hb, Nat.shiftLeft_eq, Nat.mul_comm b]
  by_cases b0 : b = 0
  · subst b
    have zero (f : ℕ) : firstDouble (N+1) f 0 = 0 := by
      induction f with
      | zero => rfl
      | succ f ih => simpa [firstDouble] using ih
    simp [zero]
  have bp : 0 < b := Nat.pos_of_ne_zero b0
  have bn : b ≤ N := Nat.le_of_not_gt hb
  have n0 : N ≠ 0 := by omega
  have dv : 0 < N / b := Nat.div_pos bn bp
  have bound := Nat.log2_self_le dv.ne'
  have lower : 2^(N/b).log2 * b ≤ N := (Nat.le_div_iff_mul_le bp).mp bound
  have upper : N < 2^((N/b).log2+1)*b := (Nat.div_lt_iff_lt_mul bp).mp Nat.lt_log2_self
  apply firstDouble_eq
  · rw [Nat.log2_two_mul n0]
    exact Nat.add_le_add_right ((Nat.le_log2 n0).mpr (bound.trans (Nat.div_le_self _ _))) 1
  · omega
  · calc
      2 ^ ((N/b).log2 + 1) * b = 2 * (2 ^ (N/b).log2 * b) := by rw [pow_succ]; ac_rfl
      _ < 2 * (N + 1) := by omega

def fastRaw (N k : ℕ) (O : List ℕ) : List ℕ :=
  (products N O).flatMap fun z => (List.range (k+1)).map fun j =>
    fastDouble N (2*(3^j*z)) - 1

theorem raw_eq_fastRaw (N k : ℕ) (O : List ℕ) : raw N k O = fastRaw N k O := by
  simp only [raw, fastRaw, firstDouble_fast]

theorem fastRaw_eq {N : ℕ} (_hN : 4 ≤ N) (k : ℕ) (O : List ℕ) : fastRaw N k O = raw N k O :=
  (raw_eq_fastRaw N k O).symm

end Search243

end

section

/- Carry the prefix products, remaining factors and ternary budget through the search.
The correctness proof identifies the carried values with the original scan rules. -/

namespace Search243

structure Cache where
  avail : List ℕ
  budget : ℕ
  num : ℕ
  den : ℕ

def cacheFrom (X : List ℕ) : Cache := ⟨avail X, budget X, 128*num X, 243*X.prod⟩

def cacheInsert (s : Cache) (p : ℕ) : Cache :=
  ⟨p :: s.avail.filter (fun q => (p+1)%q != 0), s.budget - cost (p+1),
   (p+1)*s.num, p*s.den⟩

theorem avail_prefix_cons {Q : Finset ℕ} (R : Rules Q) {X : List ℕ} {N : ℕ}
    (hN : 4 ≤ N) (h : Prefix Q X N) (hn : N ∈ Q) :
    avail (N::X) = N :: (avail X).filter (fun q => (N+1)%q != 0) := by
  have hodd := (R.prime N hn).odd_of_ne_two (by omega)
  have all : X.all (fun p => (p+1)%N != 0) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    have ⟨hq,lt⟩ := (h.2 p).mp hp
    have hne : p ≠ N-1 := by
      have pn := R.prime p hq
      by_cases hp2 : p = 2
      · omega
      obtain ⟨u,hu⟩ := pn.odd_of_ne_two hp2
      obtain ⟨v,hv⟩ := hodd
      omega
    rw [Nat.mod_eq_of_lt (show p+1<N by omega)]
    simp
  have one : (N+1)%N = 1 := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  simp [avail, List.all_cons, all, one, List.filter_filter]

theorem cacheInsert_eq {Q : Finset ℕ} (R : Rules Q) {X : List ℕ} {N : ℕ}
    (hN : 4 ≤ N) (h : Prefix Q X N) (hn : N ∈ Q) :
    cacheInsert (cacheFrom X) N = cacheFrom (N::X) := by
  simp only [cacheInsert,cacheFrom,avail_prefix_cons R hN h hn,num,List.map_cons,List.prod_cons,
    budget,List.sum_cons]
  congr 1 <;> first | omega | ac_rfl

def upperTest (s : Cache) (N : ℕ) : Bool :=
  let m := s.avail.length+s.budget
  decide (s.num*(2^64+1)*(N+1)^(m+1) < s.den*2^64*(N-1)^m*(N-3))

set_option maxRecDepth 4000 in
theorem upperTest_eq (X : List ℕ) (N : ℕ) :
    upperTest (cacheFrom X) N = true ↔ goodUpper X N := by
  rw [upperTest, decide_eq_true_eq]
  unfold goodUpper
  change 128*num X*(2^64+1)*_ < 243*X.prod*2^64*_*(N-3) ↔ _
  rw [Nat.mul_right_comm 128, Nat.mul_right_comm 243]
  rfl

def cacheNext (reject : ℕ → Bool) (s : Cache) (N : ℕ) : ℕ :=
  firstAllowed reject N (2*N-1) (fastRaw N s.budget s.avail)

theorem cacheNext_eq (reject : ℕ → Bool) (X : List ℕ) (N : ℕ) :
    cacheNext reject (cacheFrom X) N = nextAllowed reject X N := by
  simp only [cacheNext, nextAllowed, cacheFrom, raw_eq_fastRaw]

def cacheCheck (reject : ℕ → Bool) : ℕ → Cache → ℕ → Bool
  | 0, _, _ => false
  | f+1, s, N =>
    if s.den ≤ s.num then true else
    if upperTest s N then true else
    let M := cacheNext reject s N
    if 2*N-1 ≤ M then cacheCheck reject f s M else
    if N<M && upperTest s M then true else
    cacheCheck reject f (cacheInsert s M) (M+1) && cacheCheck reject f s (M+1)

theorem cachedSound {Q : Finset ℕ} (R : Rules Q) {reject : ℕ → Bool}
    (hr : ∀ p ∈ Q, reject p = false) (fuel : ℕ) (X : List ℕ) (N : ℕ) (hN : 4 ≤ N)
    (h : Prefix Q X N) (checked : cacheCheck reject fuel (cacheFrom X) N = true) : False := by
  induction fuel generalizing X N with
  | zero => simp [cacheCheck] at checked
  | succ f ih =>
    have b := firstAllowed_bounds reject (N := N) (stop := 2*N-1) (by omega)
      (raw N (budget X) (avail X))
    change N ≤ nextAllowed reject X N ∧ nextAllowed reject X N ≤ 2*N-1 at b
    let M := nextAllowed reject X N
    have hp : Prefix Q X M := prefix_jump R hr hN h
    have hl : 4 ≤ M := hN.trans b.1
    simp only [cacheCheck,cacheNext_eq] at checked
    split at checked
    · rename_i hle
      exact (Nat.not_le.mpr (R.excess X N h)) hle
    split at checked
    · rename_i hu
      exact R.deficit X N hN h ((upperTest_eq X N).mp hu)
    split at checked
    · exact ih X M hl hp checked
    split at checked
    · rename_i hu
      have t : upperTest (cacheFrom X) M = true := by
        exact (show _ ∧ _ by simpa only [Bool.and_eq_true] using hu).2
      exact R.deficit X M hl hp ((upperTest_eq X M).mp t)
    · obtain ⟨yes,no⟩ := (show _ ∧ _ by simpa only [Bool.and_eq_true] using checked)
      by_cases hm : M ∈ Q
      · change cacheCheck reject f (cacheInsert (cacheFrom X) M) (M+1) = true at yes
        rw [cacheInsert_eq R hl hp hm] at yes
        exact ih (M::X) (M+1) (by omega) (prefix_include hp hm) yes
      · exact ih X (M+1) (by omega) (prefix_exclude hp hm) no

theorem closeCached {reject : ℕ → Bool} {fuel N : ℕ} {X : List ℕ} (hN : 4 ≤ N)
    (checked : cacheCheck reject fuel (cacheFrom X) N = true) : NoPrefix reject X N :=
  fun _ R hr h => cachedSound R hr fuel X N hN h checked

end Search243

end

section

/- A common soundness theorem for a fast scanner and a sharper upper-bound test.
The context predicate can express additional information about the surviving support. -/

namespace Search243

def stateCheck (next floor : Cache → ℕ → ℕ) (upper : Cache → ℕ → Bool) :
    ℕ → Cache → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, s, N =>
    if s.den ≤ s.num then true else
    let L := floor s N
    if upper s L then true else
    let M := next s L
    if 2*L-1 ≤ M then stateCheck next floor upper fuel s M else
    if L<M && upper s M then true else
    stateCheck next floor upper fuel (cacheInsert s M) (M+1) &&
      stateCheck next floor upper fuel s (M+1)

theorem stateSound {Q : Finset ℕ} (R : Rules Q) {reject : ℕ → Bool}
    (hr : ∀ p ∈ Q, reject p = false) {next : Cache → ℕ → ℕ}
    (hnxt : ∀ s N, next s N = cacheNext reject s N) {floor : Cache → ℕ → ℕ}
    (hfloor : ∀ X N, Prefix Q X N → N ≤ floor (cacheFrom X) N ∧ Prefix Q X (floor (cacheFrom X) N))
    {upper : Cache → ℕ → Bool}
    (hupper : ∀ X N, 4 ≤ N → Prefix Q X N → upper (cacheFrom X) N = true → False)
    (fuel : ℕ) (X : List ℕ) (N : ℕ) (hN : 4 ≤ N) (h : Prefix Q X N)
    (ok : stateCheck next floor upper fuel (cacheFrom X) N = true) : False := by
  induction fuel generalizing X N with
  | zero => simp [stateCheck] at ok
  | succ f ih =>
    let L := floor (cacheFrom X) N
    have ⟨nl, hL⟩ := hfloor X N h
    have l4 : 4 ≤ L := hN.trans nl
    have b := firstAllowed_bounds reject (N := L) (stop := 2*L-1) (by omega)
      (raw L (budget X) (avail X))
    change L ≤ nextAllowed reject X L ∧ nextAllowed reject X L ≤ 2*L-1 at b
    let M := nextAllowed reject X L
    have hp : Prefix Q X M := prefix_jump R hr l4 hL
    have hl : 4 ≤ M := l4.trans b.1
    simp only [stateCheck,hnxt,cacheNext_eq] at ok
    split at ok
    · rename_i hle
      exact (Nat.not_le.mpr (R.excess X N h)) hle
    split at ok
    · rename_i hu
      exact hupper X L l4 hL hu
    split at ok
    · exact ih X M hl hp ok
    split at ok
    · rename_i hu
      exact hupper X M hl hp (show _ ∧ _ by simpa only [Bool.and_eq_true] using hu).2
    · obtain ⟨yes,no⟩ := (show _ ∧ _ by simpa only [Bool.and_eq_true] using ok)
      by_cases hm : M ∈ Q
      · change stateCheck next floor upper f (cacheInsert (cacheFrom X) M) (M+1) = true at yes
        rw [cacheInsert_eq R hl hp hm] at yes
        exact ih (M::X) (M+1) (by omega) (prefix_include hp hm) yes
      · exact ih X (M+1) (by omega) (prefix_exclude hp hm) no

theorem closeStateCheck {reject : ℕ → Bool} {next : Cache → ℕ → ℕ}
    (hnxt : ∀ s N, next s N = cacheNext reject s N) {fuel N : ℕ} {X : List ℕ} (hN : 4 ≤ N)
    (ok : stateCheck next (fun _ n => n) upperTest fuel (cacheFrom X) N = true) :
    NoPrefix reject X N := by
  intro Q R hr h
  apply stateSound R hr hnxt (fun _ _ hx => ⟨le_rfl,hx⟩) _ fuel X N hN h ok
  intro xs n hn hx hu
  exact R.deficit xs n hn hx ((upperTest_eq xs n).mp hu)

end Search243

end

section

/- A decidable heterogeneous deficit rule for the residual prime ledger. -/

namespace Search243
open Finset OMA.HeteroTail

def heteroUpper (reject : ℕ → Bool) (N cap fuel : ℕ) (X : List ℕ) : Bool :=
  let rows := RootFloor.table reject N cap fuel (avail X) (budget X)
  floorDeficit X (fun t => RootFloor.lookup cap t rows)

theorem heteroDeficit {Q : Finset ℕ} {reject : ℕ → Bool} {N cap fuel : ℕ} {X : List ℕ}
    (pr : ∀ q ∈ Q, q.Prime) (ternary : (∑ p ∈ Q, (p+1).factorization 3) ≤ 3)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ p ∈ Q, (p+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (lower : (243/128 : ℚ)*((2^64:ℚ)/(2^64+1)) ≤ ∏ p ∈ Q, (((p:ℚ)+1)/p))
    (ok : ∀ p ∈ Q, reject p = false) (n4 : 4 ≤ N) (capLe : N ≤ cap) (pref : Prefix Q X N) :
    heteroUpper reject N cap fuel X = false := by
  classical
  let lo t := RootFloor.lookup cap t (RootFloor.table reject N cap fuel (avail X) (budget X))
  have lc t : 4 ≤ lo t := n4.trans (RootFloor.floor_lo (avail X) capLe)
  have sub : X.toFinset ⊆ Q := fun p hp => ((pref.2 p).mp (List.mem_toFinset.mp hp)).1
  have ge {p : ℕ} (hp : p ∈ Q \ X.toFinset) : N ≤ p := by
    obtain ⟨pq,px⟩ := mem_sdiff.mp hp
    by_contra! h
    exact px (List.mem_toFinset.mpr ((pref.2 p).mpr ⟨pq,h⟩))
  apply floorDeficit_false pr pref lo lc lower
  apply OMA.HeteroTail.bound (Q \ X.toFinset) (avail X).toFinset N (budget X) lo n4
    (fun r _ => (by omega : 2 ≤ 4).trans (lc r)) ((by omega : 2 ≤ 4).trans (lc 3)) (lc 0)
    (fun _ hp => pr _ (mem_sdiff.mp hp).1) (fun _ hp => ge hp) (prefix_budget_le pref.1 sub ternary)
    (fun _ pc lc _ hp dv => ledger_frontier_child sub ledger pc lc hp dv)
  intro p hp htop
  let F := ordinary p
  have ha : ∀ h : F.Nonempty, F.max' h ∈ (avail X).toFinset := by
    intro ne
    have ht : top p = F.max' ne := by simp [top,F,ne]
    obtain ⟨inF,lt⟩ := Finset.mem_filter.mp (Finset.max'_mem F ne)
    have c := (ledger_frontier_child sub ledger (Nat.prime_of_mem_primeFactors inF) lt hp
      (Nat.dvd_of_mem_primeFactors inF)).1
    exact c.resolve_left (ht ▸ htop)
  have floor := RootFloor.suffix_floor (cap:=cap) (fuel:=fuel) pr n4 pref hp
    (ok _ (mem_sdiff.mp hp).1) ternary ledger ha
  change lo (if h : F.Nonempty then F.max' h else if (p+1).factorization 3=0 then 0 else 3) ≤ p at floor
  by_cases ne : F.Nonempty
  · have ht : top p = F.max' ne := by simp [top,F,ne]
    have nz : F.max' ne ≠ 0 := by
      have hl : 5 ≤ F.max' ne := (mem_filter.mp (Finset.max'_mem F ne)).2
      omega
    simpa [ne,ht,nz] using floor
  · have ht : top p = 0 := by simp [top,F,ne]
    by_cases dv : 3 ∣ p+1
    · have pv := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) dv
      simpa [ne,ht,dv,pv.ne'] using floor
    · have z := Nat.factorization_eq_zero_of_not_dvd dv
      simpa [ne,ht,dv,z] using floor

end Search243

end

section

/- Semantic interface for a cached checker using the label-dependent tail estimate. -/

namespace Search243

def cacheMetric (s : Cache) (N : ℕ) : ℕ := max N (s.num/(s.den-s.num)+1)

def cacheHetero (reject : ℕ → Bool) (s : Cache) (N : ℕ) : Bool :=
  let cap := 16*N
  let rows := RootFloor.table reject N cap 6 s.avail s.budget
  let lo := fun t => RootFloor.lookup cap t rows
  let values := s.avail.map lo
  decide (s.num*(2^64+1)*tailNumer values (lo 3) (lo 0) s.budget <
    s.den*2^64*tailDenom values (lo 3) (lo 0) s.budget)

theorem cacheHetero_eq (reject : ℕ → Bool) (X : List ℕ) (N : ℕ) :
    cacheHetero reject (cacheFrom X) N = heteroUpper reject N (16*N) 6 X := by
  unfold cacheHetero heteroUpper floorDeficit
  apply Bool.eq_iff_iff.mpr
  change decide (_ < _) = true ↔ decide (_ < _) = true
  simp only [decide_eq_true_eq]
  change 128*num X*(2^64+1)*_ < 243*X.prod*2^64*_ ↔ _
  rw [Nat.mul_right_comm 128,Nat.mul_right_comm 243]
  rfl

def cacheTight (reject : ℕ → Bool) (s : Cache) (N : ℕ) : Bool :=
  upperTest s N || cacheHetero reject s N

def TightPrefix (reject : ℕ → Bool) (X : List ℕ) (N : ℕ) : Prop :=
  ∀ (Q : Finset ℕ) (_ : Rules Q), (∀ p ∈ Q, reject p = false) →
    (∀ xs n, 4 ≤ n → Prefix Q xs n → heteroUpper reject n (16*n) 6 xs = false) →
    Prefix Q X N → False

theorem tightClose {reject : ℕ → Bool} {next : Cache → ℕ → ℕ}
    (hnxt : ∀ s N, next s N = cacheNext reject s N) {fuel N : ℕ} {X : List ℕ} (hN : 4 ≤ N)
    (ok : stateCheck next cacheMetric (cacheTight reject) fuel (cacheFrom X) N = true) :
    TightPrefix reject X N := by
  intro Q R hr ht h
  apply stateSound R hr hnxt _ _ fuel X N hN h ok
  · intro xs n hx
    exact ⟨Nat.le_max_left .., prefix_metric R hx⟩
  · intro xs n hn hx hu
    have hh := ht xs n hn hx
    have hcoarse : upperTest (cacheFrom xs) n = false := by
      by_contra! hne
      exact R.deficit xs n hn hx ((upperTest_eq xs n).mp (by simpa using hne))
    simp [cacheTight,hcoarse,cacheHetero_eq,hh] at hu

theorem tightJump {reject : ℕ → Bool} {N M : ℕ} {X : List ℕ} (hN : 4 ≤ N)
    (step : cacheNext reject (cacheFrom X) (cacheMetric (cacheFrom X) N) = M)
    (child : TightPrefix reject X M) : TightPrefix reject X N := by
  intro Q R hr ht h
  apply child Q R hr ht
  rw [← step,cacheNext_eq]
  exact prefix_jump R hr (hN.trans (Nat.le_max_left ..)) (prefix_metric R h)

theorem tightSplit {reject : ℕ → Bool} {N : ℕ} {X : List ℕ}
    (yes : TightPrefix reject (N::X) (N+1)) (no : TightPrefix reject X (N+1)) :
    TightPrefix reject X N := by
  intro Q R hr ht h
  by_cases hn : N ∈ Q
  · exact yes Q R hr ht (prefix_include h hn)
  · exact no Q R hr ht (prefix_exclude h hn)

theorem tightMetric {reject : ℕ → Bool} {N M : ℕ} {X : List ℕ}
    (step : cacheMetric (cacheFrom X) N = M) (child : TightPrefix reject X M) :
    TightPrefix reject X N := by
  intro Q R hr ht h
  apply child Q R hr ht
  rw [← step]
  exact prefix_metric R h

end Search243

end

section

/- A certificate may use a different cutoff for the label floors at each leaf. -/

namespace Search243

def flexHetero (reject : ℕ → Bool) (cap : ℕ) (s : Cache) (N : ℕ) : Bool :=
  let rows := RootFloor.table reject N cap 6 s.avail s.budget
  let lo := fun t => RootFloor.lookup cap t rows
  let values := s.avail.map lo
  decide (s.num*(2^64+1)*tailNumer values (lo 3) (lo 0) s.budget <
    s.den*2^64*tailDenom values (lo 3) (lo 0) s.budget)

theorem flexHetero_eq (reject : ℕ → Bool) (cap : ℕ) (X : List ℕ) (N : ℕ) :
    flexHetero reject cap (cacheFrom X) N = heteroUpper reject N cap 6 X := by
  unfold flexHetero heteroUpper floorDeficit
  apply Bool.eq_iff_iff.mpr
  change decide (_ < _) = true ↔ decide (_ < _) = true
  simp only [decide_eq_true_eq]
  change 128*num X*(2^64+1)*_ < 243*X.prod*2^64*_ ↔ _
  rw [Nat.mul_right_comm 128,Nat.mul_right_comm 243]
  rfl

def FlexibleOracle (Q : Finset ℕ) (reject : ℕ → Bool) : Prop :=
  ∀ xs n cap, 4 ≤ n → n ≤ cap → Prefix Q xs n → heteroUpper reject n cap 6 xs = false

def FlexiblePrefix (reject : ℕ → Bool) (X : List ℕ) (N : ℕ) : Prop :=
  ∀ (Q : Finset ℕ) (_ : Rules Q), (∀ p ∈ Q, reject p = false) →
    FlexibleOracle Q reject → Prefix Q X N → False

theorem flexHetero_false {Q : Finset ℕ} {reject : ℕ → Bool} (ht : FlexibleOracle Q reject)
    {X : List ℕ} {N cap : ℕ} (hn : 4 ≤ N) (hl : N ≤ cap) (h : Prefix Q X N) :
    flexHetero reject cap (cacheFrom X) N = false :=
  (flexHetero_eq ..).trans (ht X N cap hn hl h)

theorem flexJump {reject : ℕ → Bool} {N M : ℕ} {X : List ℕ} (hN : 4 ≤ N)
    (step : cacheNext reject (cacheFrom X) (cacheMetric (cacheFrom X) N) = M)
    (child : FlexiblePrefix reject X M) : FlexiblePrefix reject X N := by
  intro Q R hr ht h
  apply child Q R hr ht
  rw [← step,cacheNext_eq]
  exact prefix_jump R hr (hN.trans (Nat.le_max_left ..)) (prefix_metric R h)

theorem flexSplit {reject : ℕ → Bool} {N : ℕ} {X : List ℕ}
    (yes : FlexiblePrefix reject (N::X) (N+1)) (no : FlexiblePrefix reject X (N+1)) :
    FlexiblePrefix reject X N := by
  intro Q R hr ht h
  by_cases hn : N ∈ Q
  · exact yes Q R hr ht (prefix_include h hn)
  · exact no Q R hr ht (prefix_exclude h hn)

theorem flexMetric {reject : ℕ → Bool} {N M : ℕ} {X : List ℕ}
    (step : cacheMetric (cacheFrom X) N = M) (child : FlexiblePrefix reject X M) :
    FlexiblePrefix reject X N := by
  intro Q R hr ht h
  apply child Q R hr ht
  rw [← step]
  exact prefix_metric R h

end Search243

end

section

/- Scan candidates in subset order and then increasing powers of three. -/

namespace Search243

def scanCandidate (reject : ℕ → Bool) (N stop p : ℕ) : ℕ :=
  if N ≤ p ∧ p < stop ∧ reject p = false then p else stop

theorem firstAllowed_cons_scan (reject : ℕ → Bool) (N stop p : ℕ) (ps : List ℕ) :
    firstAllowed reject N stop (p :: ps) = firstAllowed reject N (scanCandidate reject N stop p) ps := by
  simp only [firstAllowed, scanCandidate]
  split <;> rfl

theorem firstAllowed_skip {reject : ℕ → Bool} {N stop : ℕ} {ps : List ℕ}
    (h : ∀ p ∈ ps, ¬ (N ≤ p ∧ p < stop)) : firstAllowed reject N stop ps = stop := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [firstAllowed, if_neg (fun hp => h p (by simp) ⟨hp.1, hp.2.1⟩)]
    exact ih (fun v hv => h v (by simp [hv]))

theorem fastDouble_ge (N b : ℕ) : b ≤ fastDouble N b := by
  rw [fastDouble]
  split
  · exact le_rfl
  · rw [Nat.shiftLeft_eq]
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

def scanThrees (reject : ℕ → Bool) (N : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, stop => stop
  | count+1, base, stop =>
    if stop ≤ N ∨ stop < base then stop else
      scanThrees reject N count (3*base) (scanCandidate reject N stop (fastDouble N base - 1))

theorem scanThrees_eq (reject : ℕ → Bool) (N count base stop : ℕ) :
    scanThrees reject N count base stop = firstAllowed reject N stop
      ((List.range count).map fun j => fastDouble N (3^j*base) - 1) := by
  induction count generalizing base stop with
  | zero => rfl
  | succ count ih =>
    rw [scanThrees]
    split
    · rename_i h
      symm
      apply firstAllowed_skip
      intro p hp
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      have hb : base ≤ 3^j*base := Nat.le_mul_of_pos_left _ (by positivity)
      have hg := fastDouble_ge N (3^j*base)
      omega
    · rw [ih, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, pow_zero, one_mul, firstAllowed_cons_scan]
      congr 1
      apply List.map_congr_left
      intro j _
      simp [pow_succ, Nat.mul_assoc]

theorem firstAllowed_append_scan (reject : ℕ → Bool) (N stop : ℕ) (xs ys : List ℕ) :
    firstAllowed reject N stop (xs ++ ys) = firstAllowed reject N (firstAllowed reject N stop xs) ys := by
  induction xs generalizing stop with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.cons_append, firstAllowed_cons_scan, ih]

theorem threes_fold_eq (reject : ℕ → Bool) (N k : ℕ) (zs : List ℕ) (stop : ℕ) :
    zs.foldl (fun m z => scanThrees reject N (k+1) (2*z) m) stop = firstAllowed reject N stop
      (zs.flatMap fun z => (List.range (k+1)).map fun j => fastDouble N (2*(3^j*z)) - 1) := by
  induction zs generalizing stop with
  | nil => rfl
  | cons z zs ih =>
    rw [List.foldl_cons, List.flatMap_cons, firstAllowed_append_scan, ih, scanThrees_eq]
    simp only [Nat.mul_left_comm (3^_) 2]

def foldNext (reject : ℕ → Bool) (s : Cache) (N : ℕ) : ℕ :=
  (products N s.avail).foldl (fun stop z => scanThrees reject N (s.budget+1) (2*z) stop) (2*N-1)

theorem foldNext_eq (reject : ℕ → Bool) (s : Cache) (N : ℕ) :
    foldNext reject s N = cacheNext reject s N :=
  threes_fold_eq reject N s.budget (products N s.avail) (2*N-1)

def subsetScan (f : ℕ → ℕ → ℕ) (N : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], a, s => f a s
  | q :: qs, a, s =>
      let after := subsetScan f N qs a s
      if a*q ≤ N then subsetScan f N qs (a*q) after else after

theorem scanProdBounds {N : ℕ} (hn : 0<N) {O : List ℕ} (hp : ∀ q ∈ O, 0<q) :
    ∀ z ∈ products N O, 0<z ∧ z≤N := by
  induction O with
  | nil => simp [products]; omega
  | cons q qs ih =>
    have hq := hp q (List.mem_cons_self ..)
    have tail := ih (fun u hu => hp u (List.mem_cons_of_mem q hu))
    intro z hz
    rcases List.mem_append.mp hz with hm | hm
    · exact tail z hm
    · obtain ⟨hm,hz⟩ := List.mem_filter.mp hm
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
      exact ⟨Nat.mul_pos hq (tail w hw).1, of_decide_eq_true hz⟩

theorem scanFoldCong (D : List ℕ) {f g : ℕ → ℕ → ℕ}
    (h : ∀ s z, z ∈ D → f s z = g s z) (s : ℕ) : D.foldl f s = D.foldl g s := by
  induction D generalizing s with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.foldl_cons]
    rw [h s z (List.mem_cons_self ..)]
    exact ih (fun a u hu => h a u (List.mem_cons_of_mem z hu)) _

theorem subsetScan_spec (f : ℕ → ℕ → ℕ) (N : ℕ) (hn : 0<N) (O : List ℕ)
    (hp : ∀ q ∈ O, 0<q) (a s : ℕ) (ha : 0<a) (ac : a≤N) :
    subsetScan f N O a s = (products N O).foldl (fun t z => if a*z≤N then f (a*z) t else t) s := by
  induction O generalizing a s with
  | nil => simp [subsetScan, products, ac]
  | cons q qs ih =>
    have hq := hp q (List.mem_cons_self ..)
    have tail : ∀ z ∈ qs, 0<z := fun z hz => hp z (List.mem_cons_of_mem q hz)
    simp only [subsetScan, products, List.foldl_append, List.foldl_filter, List.foldl_map,
      decide_eq_true_eq]
    rw [← ih tail a s ha ac]
    have norm (t z : ℕ) :
        (if q*z≤N then if a*(q*z)≤N then f (a*(q*z)) t else t else t) =
        (if (a*q)*z≤N then f ((a*q)*z) t else t) := by
      by_cases h : a*(q*z)≤N
      · have h' := (Nat.le_mul_of_pos_left (q*z) ha).trans h
        simp [Nat.mul_assoc,h,h']
      · simp [Nat.mul_assoc,h]
    simp only [norm]
    split
    · rename_i cap
      exact ih tail _ _ (Nat.mul_pos ha hq) cap
    · rename_i cap
      have keep (t z : ℕ) (hz : z ∈ products N qs) :
          (if a*q*z≤N then f (a*q*z) t else t) = t := by
        have pos := (scanProdBounds hn tail z hz).1
        have large := Nat.le_mul_of_pos_right (a*q) pos
        rw [if_neg (by omega)]
      rw [scanFoldCong (products N qs) keep]
      simp

theorem subsetScan_eq (f : ℕ → ℕ → ℕ) {N : ℕ} (hn : 0<N) (O : List ℕ)
    (hp : ∀ q ∈ O, 0<q) (s : ℕ) :
    subsetScan f N O 1 s = (products N O).foldl (fun t z => f z t) s := by
  rw [subsetScan_spec f N hn O hp 1 s (by decide) hn]
  apply scanFoldCong
  intro t z hz
  simp [(scanProdBounds hn hp z hz).2]

def fusedNext (reject : ℕ → Bool) (s : Cache) (N : ℕ) : ℕ :=
  if N = 0 ∨ 0 ∈ s.avail then foldNext reject s N else
    subsetScan (fun z stop => scanThrees reject N (s.budget+1) (2*z) stop) N s.avail 1 (2*N-1)

theorem fusedNext_eq (reject : ℕ → Bool) (s : Cache) (N : ℕ) :
    fusedNext reject s N = cacheNext reject s N := by
  rw [← foldNext_eq, fusedNext]
  split
  · rfl
  · rename_i h
    apply subsetScan_eq
    · omega
    · intro q hq
      by_contra! he
      exact h (Or.inr (show 0 ∈ s.avail by simpa [show q = 0 by omega] using hq))

end Search243

end

section

/- Bounds for scanning one power-of-two series with a decreasing cap. -/

namespace Search243.RootFloor

theorem series_ge_of_start (reject : ℕ → Bool) (N : ℕ) {lower cap : ℕ}
    (hc : lower ≤ cap) (fuel s : ℕ) (hs : lower ≤ s-1) :
    lower ≤ series reject N cap fuel s := by
  induction fuel generalizing s with
  | zero => exact le_min hc (hs.trans (le_max_right ..))
  | succ f ih =>
    rw [series]
    split
    · exact hc
    split
    · exact hs
    · exact ih (2*s) (by omega)

theorem series_cap_min (reject : ℕ → Bool) (N : ℕ) {c cap : ℕ} (hc : c ≤ cap)
    (fuel s : ℕ) : series reject N c fuel s = min c (series reject N cap fuel s) := by
  induction fuel generalizing s with
  | zero => simp only [series, ← min_assoc, min_eq_left hc]
  | succ f ih =>
    by_cases early : c ≤ s-1
    · rw [min_eq_left (series_ge_of_start reject N hc (f+1) s early)]
      simp [series, early]
    · have later : ¬ cap ≤ s-1 := fun h => early (hc.trans h)
      simp only [series, if_neg early, if_neg later]
      split
      · exact (min_eq_right (by omega)).symm
      · exact ih _

theorem baseFloor_cap_min (reject : ℕ → Bool) (N : ℕ) {c cap : ℕ} (hc : c ≤ cap)
    (fuel u : ℕ) : baseFloor reject N c fuel u = min c (baseFloor reject N cap fuel u) :=
  series_cap_min reject N hc fuel _

def shiftBaseFloor (reject : ℕ → Bool) (N cap fuel u : ℕ) : ℕ :=
  let v := 2*u
  series reject N cap fuel (v <<< ((N+1)/v).log2)

theorem shiftBaseFloor_eq (reject : ℕ → Bool) (N cap fuel u : ℕ) :
    shiftBaseFloor reject N cap fuel u = baseFloor reject N cap fuel u := by
  simp only [shiftBaseFloor, baseFloor, Nat.shiftLeft_eq]
  rw [Nat.mul_comm (2*u)]

end Search243.RootFloor

end

section

/- A new largest ordinary label contributes exactly its own rows to the floor table. -/

namespace Search243.RootFloor

def groupRows (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  ((tagged cap rs).filter (fun zu => r*zu.1 ≤ cap)).flatMap fun zu =>
    (List.range (k+1)).map fun j => (r, baseFloor reject N cap fuel (3^j*(r*zu.1)))

theorem tagged_lt_largest {r cap : ℕ} (hr : 0 < r) (rs : List ℕ)
    (hs : ∀ q ∈ rs, q < r) : ∀ u ∈ tagged cap rs, u.2 < r := by
  induction rs with
  | nil => simpa [tagged] using hr
  | cons q qs ih =>
    have hq := hs q (List.mem_cons_self ..)
    have htail := ih (fun v hv => hs v (List.mem_cons_of_mem q hv))
    intro u hu
    rcases List.mem_append.mp hu with h | h
    · exact htail u h
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
      exact max_lt hq (htail v hv)

theorem table_cons_group (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ)
    (hr : 3 < r) (hs : ∀ q ∈ rs, q < r) : table reject N cap fuel (r :: rs) k =
      table reject N cap fuel rs k ++ groupRows reject N cap fuel r rs k := by
  simp only [table, tagged, List.flatMap_append, groupRows, List.filter_map, List.flatMap_map,
    Function.comp_def]
  apply congrArg (List.append (table reject N cap fuel rs k))
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro u hu
  have b := tagged_lt_largest (by omega : 0 < r) rs hs u (List.mem_filter.mp hu).1
  simp only [max_eq_left b.le, label, show r ≠ 0 by omega, false_and, if_false]

theorem groupRows_tag (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ) :
    ∀ s ∈ groupRows reject N cap fuel r rs k, s.1 = r := by
  intro s hs
  obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hs
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
  rfl

theorem table_lt_largest (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ)
    (hr : 3 < r) (hs : ∀ q ∈ rs, q < r) : ∀ u ∈ table reject N cap fuel rs k, u.1 < r := by
  intro u hu
  obtain ⟨z, hz, hj⟩ := List.mem_flatMap.mp hu
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hj
  have b := tagged_lt_largest (by omega : 0 < r) rs hs z hz
  change label z.2 j < r
  unfold label
  split <;> assumption

theorem group_lookup_append (cap t : ℕ) (xs ys : List (ℕ × ℕ)) :
    lookup cap t (xs ++ ys) = min (lookup cap t xs) (lookup cap t ys) := by
  induction xs with
  | nil => simp [lookup, min_eq_right (lookup_le_cap cap t ys)]
  | cons x xs ih =>
    by_cases h : x.1 = t <;> simp [lookup, h, ih, min_assoc]

theorem group_lookup_missing (cap t : ℕ) (xs : List (ℕ × ℕ)) (h : ∀ x ∈ xs, x.1 ≠ t) :
    lookup cap t xs = cap := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [lookup, if_neg (h x (List.mem_cons_self ..))]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

theorem lookup_cons_other (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ)
    (hr : 3 < r) (hs : ∀ q ∈ rs, q < r) (t : ℕ) (hne : t ≠ r) :
    lookup cap t (table reject N cap fuel (r :: rs) k) = lookup cap t (table reject N cap fuel rs k) := by
  rw [table_cons_group reject N cap fuel r rs k hr hs, group_lookup_append,
    group_lookup_missing cap t (groupRows reject N cap fuel r rs k)
      (fun u hu => (groupRows_tag reject N cap fuel r rs k u hu) ▸ Ne.symm hne)]
  exact min_eq_left (lookup_le_cap ..)

theorem lookup_cons_self (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ)
    (hr : 3 < r) (hs : ∀ q ∈ rs, q < r) :
    lookup cap r (table reject N cap fuel (r :: rs) k) = lookup cap r (groupRows reject N cap fuel r rs k) := by
  rw [table_cons_group reject N cap fuel r rs k hr hs, group_lookup_append,
    group_lookup_missing cap r (table reject N cap fuel rs k)
      (fun u hu => (table_lt_largest reject N cap fuel r rs k hr hs u hu).ne)]
  exact min_eq_right (lookup_le_cap ..)

end Search243.RootFloor

end

section

/- Compute the floor for subsets with a prescribed largest ordinary prime. -/

namespace Search243

open RootFloor

def floorStream (reject : ℕ → Bool) (N fuel : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, stop => stop
  | j+1, base, stop =>
    floorStream reject N fuel j (3*base) (shiftBaseFloor reject N stop fuel base)

theorem floorStream_eq (reject : ℕ → Bool) (N cap fuel count base stop : ℕ) (hc : stop ≤ cap) :
    floorStream reject N fuel count base stop =
      (List.range count).foldl (fun acc j => min acc (baseFloor reject N cap fuel (3^j * base))) stop := by
  induction count generalizing base stop with
  | zero => rfl
  | succ count ih =>
    rw [floorStream, shiftBaseFloor_eq, baseFloor_cap_min reject N hc]
    rw [ih _ _ ((min_le_left ..).trans hc), List.range_succ_eq_map]
    simp only [List.foldl_cons, List.foldl_map, pow_zero, one_mul, pow_succ, Nat.mul_assoc]

theorem floorStream_le (reject : ℕ → Bool) (N fuel count base stop : ℕ) :
    floorStream reject N fuel count base stop ≤ stop := by
  induction count generalizing base stop with
  | zero => exact le_rfl
  | succ count ih =>
    rw [floorStream, shiftBaseFloor_eq, baseFloor_cap_min reject N (le_refl stop)]
    exact (ih _ _).trans (min_le_left ..)

theorem floor_lookup_min (c s t : ℕ) (rows : List (ℕ × ℕ)) :
    lookup (min c s) t rows = min c (lookup s t rows) := by
  induction rows with
  | nil => rfl
  | cons p ps ih => simp only [lookup, ih]; split <;> simp [min_left_comm]

theorem floor_lookup_fold (s t : ℕ) (rows : List (ℕ × ℕ)) :
    lookup s t rows = rows.foldl (fun c p => if p.1=t then min p.2 c else c) s := by
  induction rows generalizing s with
  | nil => rfl
  | cons p ps ih =>
    simp only [lookup, List.foldl_cons]
    split
    · rw [← ih, floor_lookup_min]
    · exact ih _

theorem tagged_products (cap : ℕ) (rs : List ℕ) :
    (tagged cap rs).map Prod.fst = products cap rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [tagged, products, List.map_append, ← ih]
    congr 1
    generalize tagged cap rs = D
    induction D with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.filter_cons]
      split <;> simp_all

theorem group_scan_fold (reject : ℕ → Bool) (N cap fuel k r : ℕ) (rs : List ℕ) :
    lookup cap r (groupRows reject N cap fuel r rs k) =
      (products cap rs).foldl (fun s z => if r*z ≤ cap then
          floorStream reject N fuel (k+1) (r*z) s else s) cap := by
  rw [floor_lookup_fold, groupRows, List.foldl_flatMap, List.foldl_filter, ← tagged_products, List.foldl_map]
  generalize tagged cap rs = D
  suffices hs : ∀ s ≤ cap,
    D.foldl (fun w z => if r*z.1 ≤ cap then (List.range (k+1)).foldl
      (fun a j => min a (baseFloor reject N cap fuel (3^j*(r*z.1)))) w else w) s =
    D.foldl (fun w z => if r*z.1 ≤ cap then floorStream reject N fuel (k+1) (r*z.1) w else w) s by
    simpa only [List.foldl_map, decide_eq_true_eq, if_true, min_comm] using hs cap le_rfl
  induction D with
  | nil => intros; rfl
  | cons z zs ih =>
    intro s hs
    simp only [List.foldl_cons]
    by_cases hz : r*z.1 ≤ cap
    · simp only [if_pos hz, ← floorStream_eq reject N cap fuel (k+1) (r*z.1) s hs]
      exact ih _ ((floorStream_le ..).trans hs)
    · simpa only [if_neg hz] using ih s hs

def ordinaryFloor (reject : ℕ → Bool) (N cap fuel k r : ℕ) (rs : List ℕ) : ℕ :=
  if r ≤ cap then subsetScan (fun u s => floorStream reject N fuel (k+1) u s) cap rs r cap
  else cap

theorem ordinaryFloor_eq (reject : ℕ → Bool) (N cap fuel k r : ℕ) (rs : List ℕ)
    (hr : 0 < r) (hs : ∀ q ∈ rs, 0 < q) :
    ordinaryFloor reject N cap fuel k r rs = lookup cap r (groupRows reject N cap fuel r rs k) := by
  rw [group_scan_fold, ordinaryFloor]
  split
  · rename_i h
    exact subsetScan_spec _ _ (hr.trans_le h) _ hs _ _ hr h
  · rename_i h
    have pos : ∀ z ∈ products cap rs, 0 < z := by
      induction rs with
      | nil => simp [products]
      | cons q qs ih =>
        intro z hz
        rcases List.mem_append.mp hz with hm | hm
        · exact ih (fun y hy => hs y (by simp [hy])) z hm
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
          exact Nat.mul_pos (hs _ (by simp)) (ih (fun y hy => hs y (by simp [hy])) _ hx)
    have skip (t z : ℕ) (hz : z ∈ products cap rs) :
        (if r*z ≤ cap then floorStream reject N fuel (k+1) (r*z) t else t) = t := by
      have := Nat.le_mul_of_pos_right r (pos z hz)
      rw [if_neg (by omega)]
    rw [scanFoldCong (products cap rs) skip]
    simp

end Search243

end

section

/- Evaluate each ordinary floor only on subsets whose largest label is the requested one. -/

namespace Search243

def groupedFloors (reject : ℕ → Bool) (N cap fuel k : ℕ) : List ℕ → List ℕ
  | [] => []
  | r :: rs => ordinaryFloor reject N cap fuel k r rs :: groupedFloors reject N cap fuel k rs

theorem groupedFloors_eq (reject : ℕ → Bool) (N cap fuel k : ℕ) (O : List ℕ)
    (hs : O.Pairwise (· > ·)) (hp : ∀ q ∈ O, 3 < q) :
    groupedFloors reject N cap fuel k O =
      O.map (fun t => RootFloor.lookup cap t (RootFloor.table reject N cap fuel O k)) := by
  induction O with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    have hr := hp r (List.mem_cons_self ..)
    have ht : ∀ q ∈ rs, 3 < q := fun q hq => hp q (List.mem_cons_of_mem r hq)
    simp only [groupedFloors, List.map_cons]
    congr 1
    · rw [RootFloor.lookup_cons_self reject N cap fuel r rs k hr hhead]
      apply ordinaryFloor_eq
      · omega
      · intro q hq; exact lt_trans (by decide) (ht q hq)
    · rw [ih htail ht]
      apply List.map_congr_left
      intro t htr
      exact (RootFloor.lookup_cons_other reject N cap fuel r rs k hr hhead t (hhead t htr).ne).symm

theorem floor_small_label (reject : ℕ → Bool) (N cap fuel k tag : ℕ) (hsmall : tag ≤ 3)
    (O : List ℕ) (hs : O.Pairwise (· > ·)) (hp : ∀ q ∈ O, 3 < q) :
    RootFloor.lookup cap tag (RootFloor.table reject N cap fuel O k) =
      RootFloor.lookup cap tag (RootFloor.table reject N cap fuel [] k) := by
  induction O with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    have hr := hp r (List.mem_cons_self ..)
    rw [RootFloor.lookup_cons_other reject N cap fuel r rs k hr hhead tag (by omega)]
    exact ih htail (fun q hq => hp q (List.mem_cons_of_mem r hq))

def fastFlexHetero (reject : ℕ → Bool) (cap : ℕ) (s : Cache) (N : ℕ) : Bool :=
  if s.avail.Pairwise (· > ·) ∧ (s.avail.all fun q => decide (3 < q)) = true then
    let emptyRows := RootFloor.table reject N cap 6 [] s.budget
    let v := groupedFloors reject N cap 6 s.budget s.avail
    let u := RootFloor.lookup cap 3 emptyRows
    let m := RootFloor.lookup cap 0 emptyRows
    decide (s.num*(2^64+1)*tailNumer v u m s.budget < s.den*2^64*tailDenom v u m s.budget)
  else flexHetero reject cap s N

theorem fastFlexHetero_eq (reject : ℕ → Bool) (cap : ℕ) (s : Cache) (N : ℕ) :
    fastFlexHetero reject cap s N = flexHetero reject cap s N := by
  rw [fastFlexHetero]
  split
  · rename_i h
    have hp : ∀ q ∈ s.avail, 3 < q := by simpa using List.all_eq_true.mp h.2
    simp only [flexHetero, groupedFloors_eq _ _ _ _ _ _ h.1 hp,
      floor_small_label reject N cap 6 s.budget 3 (by decide) s.avail h.1 hp,
      floor_small_label reject N cap 6 s.budget 0 (by decide) s.avail h.1 hp]
  · rfl

def fastHetero (reject : ℕ → Bool) (s : Cache) (N : ℕ) : Bool :=
  fastFlexHetero reject (16*N) s N

theorem fastHetero_eq (reject : ℕ → Bool) (s : Cache) (N : ℕ) :
    fastHetero reject s N = cacheHetero reject s N := fastFlexHetero_eq reject (16*N) s N

end Search243

end

section

/- Prune all supersets of a product whose first double already exceeds the current floor. -/

namespace Search243

open RootFloor

theorem floorStream_of_large (reject : ℕ → Bool) (N fuel count a stop : ℕ)
    (hs : stop ≤ 2*a-1) : floorStream reject N fuel count a stop = stop := by
  induction count generalizing a with
  | zero => rfl
  | succ count ih =>
    rw [floorStream, shiftBaseFloor_eq]
    have big : stop ≤ baseFloor reject N stop fuel a := by
      unfold baseFloor
      apply series_ge_of_start reject N le_rfl
      have hmul := Nat.le_mul_of_pos_left (2*a) (Nat.two_pow_pos (((N+1)/(2*a)).log2))
      omega
    have bounded := baseFloor_cap_min reject N (le_refl stop) fuel a
    have hcut : baseFloor reject N stop fuel a = stop := by omega
    rw [hcut]
    exact ih (3*a) (by omega)

theorem floorSubset_le (reject : ℕ → Bool) (N cap fuel t : ℕ) (rs : List ℕ) (a stop : ℕ) :
    subsetScan (fun u s => floorStream reject N fuel t u s) cap rs a stop ≤ stop := by
  induction rs generalizing a stop with
  | nil => exact floorStream_le ..
  | cons r rs ih =>
    simp only [subsetScan]
    split
    · exact (ih _ _).trans (ih _ _)
    · exact ih _ _

theorem floorSubset_of_large (reject : ℕ → Bool) (N cap fuel t : ℕ) (rs : List ℕ)
    (pos : ∀ q ∈ rs, 0 < q) (a stop : ℕ) (hs : stop ≤ 2*a-1) :
    subsetScan (fun u s => floorStream reject N fuel t u s) cap rs a stop = stop := by
  induction rs generalizing a with
  | nil => exact floorStream_of_large _ _ _ _ _ _ hs
  | cons q qs ih =>
    have hq := pos q (List.mem_cons_self ..)
    have tail : ∀ y ∈ qs, 0<y := fun y hy => pos y (List.mem_cons_of_mem q hy)
    simp only [subsetScan, ih tail a hs]
    split
    · apply ih tail
      have h := Nat.le_mul_of_pos_right a hq
      omega
    · rfl

def floorSubsetTight (reject : ℕ → Bool) (N fuel t : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], a, stop => floorStream reject N fuel t a stop
  | q::qs, a, stop =>
    let after := floorSubsetTight reject N fuel t qs a stop
    let next := a*q
    if 2*next ≤ after then floorSubsetTight reject N fuel t qs next after else after

theorem floorSubsetTight_eq (reject : ℕ → Bool) (N cap fuel t : ℕ) (rs : List ℕ)
    (pos : ∀ q ∈ rs, 0 < q) (a stop : ℕ) (hs : stop ≤ cap) :
    floorSubsetTight reject N fuel t rs a stop =
    subsetScan (fun u s => floorStream reject N fuel t u s) cap rs a stop := by
  induction rs generalizing a stop with
  | nil => rfl
  | cons q qs ih =>
    have tail : ∀ y ∈ qs, 0<y := fun y hy => pos y (List.mem_cons_of_mem q hy)
    simp only [floorSubsetTight, subsetScan, ih tail a stop hs]
    generalize he : subsetScan (fun u s => floorStream reject N fuel t u s) cap qs a stop = d
    have hd : d ≤ cap := he ▸ (floorSubset_le reject N cap fuel t qs a stop).trans hs
    by_cases h : 2*(a*q) ≤ d
    · rw [if_pos h, if_pos (show a*q ≤ cap by omega)]
      exact ih tail _ _ hd
    · rw [if_neg h]
      split
      · exact (floorSubset_of_large _ _ _ _ _ _ tail _ _ (by omega)).symm
      · rfl

def tightOrdinary (reject : ℕ → Bool) (N cap fuel k r : ℕ) (rs : List ℕ) : ℕ :=
  if 2*r ≤ cap then floorSubsetTight reject N fuel (k+1) rs r cap else cap

theorem tightOrdinary_eq (reject : ℕ → Bool) (N cap fuel k r : ℕ) (rs : List ℕ)
    (pos : ∀ q ∈ rs, 0 < q) : tightOrdinary reject N cap fuel k r rs = ordinaryFloor reject N cap fuel k r rs := by
  rw [tightOrdinary, ordinaryFloor]
  by_cases h : 2*r ≤ cap
  · rw [if_pos h, if_pos (show r ≤ cap by omega)]
    exact floorSubsetTight_eq _ _ _ _ _ _ pos _ _ le_rfl
  · rw [if_neg h]
    split
    · exact (floorSubset_of_large _ _ _ _ _ _ pos _ _ (by omega)).symm
    · rfl

def tightGroupedFloors (reject : ℕ → Bool) (N cap fuel k : ℕ) : List ℕ → List ℕ
  | [] => []
  | r :: rs => tightOrdinary reject N cap fuel k r rs :: tightGroupedFloors reject N cap fuel k rs

theorem tightGroupedFloors_eq (reject : ℕ → Bool) (N cap fuel k : ℕ) (rs : List ℕ)
    (pos : ∀ q ∈ rs, 0 < q) :
    tightGroupedFloors reject N cap fuel k rs = groupedFloors reject N cap fuel k rs := by
  induction rs with
  | nil => rfl
  | cons q qs ih =>
    have ht : ∀ y ∈ qs, 0<y := fun y hy => pos y (List.mem_cons_of_mem q hy)
    simp only [tightGroupedFloors, groupedFloors, ih ht, tightOrdinary_eq _ _ _ _ _ _ _ ht]

def tightFlexHetero (reject : ℕ → Bool) (cap : ℕ) (s : Cache) (N : ℕ) : Bool :=
  if s.avail.Pairwise (· > ·) ∧ (s.avail.all fun q => decide (3 < q)) = true then
    let specialRows := RootFloor.table reject N cap 6 [] s.budget
    let v := tightGroupedFloors reject N cap 6 s.budget s.avail
    let u := RootFloor.lookup cap 3 specialRows
    let m := RootFloor.lookup cap 0 specialRows
    decide (s.num*(2^64+1)*tailNumer v u m s.budget < s.den*2^64*tailDenom v u m s.budget)
  else flexHetero reject cap s N

theorem tightFlexHetero_eq (reject : ℕ → Bool) (cap : ℕ) (s : Cache) (N : ℕ) :
    tightFlexHetero reject cap s N = flexHetero reject cap s N := by
  rw [← fastFlexHetero_eq, tightFlexHetero, fastFlexHetero]
  split
  · rename_i h
    have hp : ∀ q ∈ s.avail, 3 < q := by simpa using List.all_eq_true.mp h.2
    rw [tightGroupedFloors_eq _ _ _ _ _ _ (fun q hq => lt_trans (by decide) (hp q hq))]
  · rfl

end Search243

end

section

/- Cached singleton-mark operations, with grouped successor floors and a streamed candidate scan. -/

namespace Search243.OneLock
open Finset LockCheck

def cacheOrdinary (j : ℕ) (s : OneCache.State) (p : ℕ) : Bool :=
  decide (valCost p ≤ s.remaining-OneCache.reservedCost s j)

def cacheMark (j : ℕ) (s : OneCache.State) (p : ℕ) : Bool :=
  s.pending && (valCost p == j)

def discard (reject : ℕ → Bool) (j : ℕ) (s : OneCache.State) (p : ℕ) : Bool :=
  reject p || !(cacheOrdinary j s p || cacheMark j s p)

def basicJump (reject : ℕ → Bool) (j : ℕ) (s : OneCache.State) (N : ℕ) : ℕ :=
  firstAllowed (discard reject j s) N (2*N-1) (raw N s.remaining s.free)

def cachedOps (reject : ℕ → Bool) (H j : ℕ) : Ops OneCache.State where
  dead := fun s => decide (s.den ≤ s.num ∨ s.remaining < OneCache.reservedCost s j)
  floor := OneCache.metric
  cut := OneCache.under reject H j
  jump := basicJump reject j
  ordinary := cacheOrdinary j
  mark := cacheMark j
  take := OneCache.insert

theorem basicJump_eq (reject : ℕ → Bool) (j : ℕ) (X Z : List ℕ) (N : ℕ) :
    basicJump reject j (OneCache.fromPrefix X Z) N = next reject j X Z N := by cases Z <;> rfl

theorem cached_agrees (reject : ℕ → Bool) (H j : ℕ) :
    Agrees (cachedOps reject H j) OneCache.fromPrefix reject H j := by
  constructor
  · intro X Z; cases Z <;> rfl
  · exact OneCache.metric_eq
  · intro X Z N _ _ _ h
    exact OneCache.under_eq reject H j X Z N ▸ h
  · intro X Z N n4 _ _
    change N ≤ basicJump .. ∧ _
    rw [show (cachedOps reject H j).jump = basicJump reject j from rfl, basicJump_eq]
    exact ⟨(firstAllowed_bounds _ (show N ≤ 2*N-1 by omega) _).1,le_rfl⟩
  · intro X Z p; cases Z <;> rfl
  · intro X Z p; rfl
  · intro Q D X Z p b prime p4 px pz hp
    cases b
    · exact OneCache.insert_ordinary prime p4 px pz hp
    · exact OneCache.insert_marked prime p4 px hp

def fastCut (reject : ℕ → Bool) (H j : ℕ) (s : OneCache.State) (N : ℕ) : Bool :=
  let k := s.remaining-OneCache.reservedCost s j
  let m := if s.pending then 1 else 0
  let cap := 16*N
  let rows := RootFloor.table reject N cap 7 [] k
  let values := tightGroupedFloors reject N cap 7 k s.free
  let lo3 := RootFloor.lookup cap 3 rows
  let lo0 := RootFloor.lookup cap 0 rows
  decide (s.num*(H+1)*tailNumer values lo3 lo0 k*(N+1)^m < s.den*H*tailDenom values lo3 lo0 k*N^m)

theorem fastCut_eq (reject : ℕ → Bool) (H j : ℕ) (s : OneCache.State) (N : ℕ)
    (hs : s.free.Pairwise (· > ·)) (hp : ∀ q ∈ s.free, 3 < q) :
    fastCut reject H j s N = OneCache.under reject H j s N := by
  have pos : ∀ q ∈ s.free, 0 < q := fun q h => (by decide : 0 < 3).trans (hp q h)
  simp only [fastCut,OneCache.under,
    tightGroupedFloors_eq reject N (16*N) 7 (s.remaining-OneCache.reservedCost s j) s.free pos,
    groupedFloors_eq reject N (16*N) 7 (s.remaining-OneCache.reservedCost s j) s.free hs hp,
    floor_small_label reject N (16*N) 7 (s.remaining-OneCache.reservedCost s j) 3 (by decide) s.free hs hp,
    floor_small_label reject N (16*N) 7 (s.remaining-OneCache.reservedCost s j) 0 (by decide) s.free hs hp]

def fastJump (reject : ℕ → Bool) (j : ℕ) (s : OneCache.State) (N : ℕ) : ℕ :=
  subsetScan (fun z stop => scanThrees (discard reject j s) N (s.remaining+1) (2*z) stop)
    N s.free 1 (2*N-1)

theorem fastJump_eq (reject : ℕ → Bool) (j : ℕ) (s : OneCache.State) (N : ℕ)
    (n0 : 0<N) (pos : ∀ r ∈ s.free, 0<r) :
    fastJump reject j s N = basicJump reject j s N := by
  rw [fastJump,subsetScan_eq _ n0 s.free pos,threes_fold_eq]
  unfold basicJump
  rw [raw_eq_fastRaw]
  rfl

def fastOps (reject : ℕ → Bool) (H j : ℕ) : Ops OneCache.State :=
  { cachedOps reject H j with cut := fastCut reject H j, jump := fastJump reject j }

theorem fast_agrees (reject : ℕ → Bool) (H j : ℕ) :
    Agrees (fastOps reject H j) OneCache.fromPrefix reject H j := by
  have prior := cached_agrees reject H j
  have member {X Z : List ℕ} {q : ℕ} (hq : q∈(OneCache.fromPrefix X Z).free) : q∈X :=
    (List.mem_filter.mp (List.mem_filter.mp hq).1).1
  refine ⟨prior.dead,prior.floor,?_,?_,prior.ordinary,prior.mark,prior.take⟩
  · intro X Z N n4 prime sorted h
    have hs : (OneCache.fromPrefix X Z).free.Pairwise (· > ·) := (sorted.filter _).filter _
    have hp (q) (hq : q∈(OneCache.fromPrefix X Z).free) := (prime q (member hq)).2
    change fastCut reject H j (OneCache.fromPrefix X Z) N = true at h
    rw [fastCut_eq reject H j _ N hs hp,OneCache.under_eq] at h
    exact h
  · intro X Z N n4 prime sorted
    have pos (q) (hq : q∈(OneCache.fromPrefix X Z).free) : 0<q := (prime q (member hq)).1.pos
    change N ≤ fastJump reject j (OneCache.fromPrefix X Z) N ∧ _
    change N ≤ fastJump reject j (OneCache.fromPrefix X Z) N ∧ fastJump reject j (OneCache.fromPrefix X Z) N ≤ _
    rw [fastJump_eq reject j _ N (by omega) pos]
    exact prior.jump X Z N n4 prime sorted

end Search243.OneLock

end

section

/- Reusable joins for independently kernel-evaluated search subtrees. -/

namespace Search243.OneLock
open Finset LockCheck

def Block {A : Type} (ops : Ops A) (s : A) (N : ℕ) : Prop :=
  ∀ (d : ℕ) (Q : Finset ℕ) (holds : A → ℕ → Prop), Valid ops d Q holds → holds s N → False

/-- Two bits encode an instruction. Zero at the end of a subtree signals failure. -/
def twoBits {A : Type} (_ : A) (_ : ℕ) (bits : ℕ) : Step × ℕ :=
  (if bits%4=0 then .upper else if bits%4=1 then .advance else .split, bits/4)

theorem blockTape {A : Type} {ops : Ops A} (s : A) (N f bits : ℕ)
    (verified : tape ops twoBits f s N bits ≠ 0) : Block ops s N :=
  fun _ _ _ rules h => tape_sound rules twoBits f s N bits h verified

theorem blockJump {A : Type} {ops : Ops A} {s : A} {N M : ℕ}
    (step : ops.jump s (ops.floor s N) = M) (child : Block ops s M) : Block ops s N := by
  intro d Q holds rules h
  apply child d Q holds rules
  rw [← step]
  exact rules.jump s _ (rules.floor s N h)

theorem blockSplit {A : Type} {ops : Ops A} {s : A} {N L : ℕ}
    (floor : ops.floor s N = L)
    (marked : ops.mark s L=true → Block ops (ops.take s L true) (L+1))
    (ordinary : ops.ordinary s L=true → Block ops (ops.take s L false) (L+1))
    (absent : Block ops s (L+1)) : Block ops s N := by
  intro d Q holds rules h
  have hl := rules.floor s N h
  rw [floor] at hl
  by_cases md : L=d
  · obtain ⟨test,p⟩ := rules.marked s L hl md
    exact marked test d Q holds rules p
  by_cases pq : L∈Q
  · obtain ⟨test,p⟩ := rules.ordinary s L hl md pq
    exact ordinary test d Q holds rules p
  · exact absent d Q holds rules (rules.absent s L hl pq)

theorem closeBlock {A : Type} {ops : Ops A} {pack} {H d j : ℕ} {Q : Finset ℕ}
    {reject : ℕ → Bool} (agreement : Agrees ops pack reject H j)
    (res : Family.Support H Q {d}) (cd : (d+1).factorization 3=j)
    (accepted : ∀ p∈Q,reject p=false) (block : Block ops (pack [] []) 5) : False := by
  have start (S : Finset ℕ) (sub : S⊆Q) : Prefix S [] 5 := by
    refine ⟨List.nodup_nil,fun p => ?_⟩
    simp only [List.not_mem_nil,false_iff,not_and]
    intro hs lt
    have pr := res.allowed p (sub hs)
    have ne : p≠4 := fun eq => (by decide : ¬Nat.Prime 4) (eq ▸ pr.1)
    omega
  exact block _ _ _ (validOfAgrees res cd accepted agreement)
    ⟨by decide,[],[],rfl,start Q (fun _ h => h),start {d} res.marked,List.Pairwise.nil⟩

end Search243.OneLock

end

section

/- Proper gcd witnesses for the successor-product searches with 11 reserved. -/

namespace ElevenScreen

private def bad (p m : Nat) : Bool :=
  let g := Nat.gcd p m
  decide (1 < g ∧ g < p)

private theorem bad_false {p : Nat} (hp : p.Prime) (m : Nat) : bad p m = false := by
  rcases hp.eq_one_or_self_of_dvd (p.gcd m) (Nat.gcd_dvd_left _ _) with e | e <;> simp [bad,e]

private def bank0 (i : Nat) : Nat :=
  if i < 23 then
    if i < 11 then
      if i < 5 then
        if i < 2 then
          if i < 1 then
            451605
          else
            78234255521449253908650696026487426877248286430526714073777011083796550398615340478518308857529088795266507354123514045656985996190884178104853865892917285209524892349337761986213547753848766514612749401783660948640952095
        else
          if i < 3 then
            9499327765417639770272570178880392890841097637008703364763315722680973836150618425276612451110199079698709376964813447913400343830840004650427461891651764576799338742501258532071284372670012708369
          else
            if i < 4 then
              4017727165092486081040926548985243817302696704012270334632368357340042919711724949149887086164993326125035945392705675529617022482735873188200346031362937225007021513361281139045231183994257122683373551
            else
              4144742330460981539393543453685248249814944650864319906631209899988913515455497434168779803557783757684301346021415608315592098184486915631743309773309634437614079056575370081550032057754470800024743508547208785840496685
      else
        if i < 8 then
          if i < 6 then
            338148212311201731117011726365850960200541203317464032491030143289112264006602496576652702234332314906513073508863544871125684796020291048414932778830319135871584222988829327003983438672512062396916212222206431566277613202279341219773433458656205983179
          else
            if i < 7 then
              674246064726912641791030988640009417220941761388357465725761065848191193413080151144717655872543933905133659949614645642167160489830299055497598149297163241742482449725598689555
            else
              1787095743095935052241316117278338985586725035380550919753662767921600926384371474164678134429317268504852257598455242486200461229503089180279949291695660080230024581756575990490227683855
        else
          if i < 9 then
            28145506911775735547794479220123098086250513069386596584372944198666295101185450761660402528787071746039256642961866420449281550757696156684317078725616215175347392196998226707635022320273429647082152369
          else
            if i < 10 then
              1164093073340625300003512482048550518855366201928529118216305610539384975877850587060101355523028316704656823398366119441046707762722719426298406473349164468848086718023361269
            else
              83489336476975194832449187109457805289806456908129863875056693950615948147257679629426635673509534746210610565735025821040774054646844063088483265859069823329074423522554408208245308306182171159307427662684239
    else
      if i < 17 then
        if i < 14 then
          if i < 12 then
            6169192632617571768190103145557970746176708122988395974336343645911771414810262732703102933567763078644932897354253042924091610575676243448564291781644075149972157
          else
            if i < 13 then
              37810556260787582724702333042402795686214922111302867819326860252856718655291766824502145296474373424657518991583452784692837253726371534853926420703941441485228393117569717
            else
              145904145884220374474342879739997823361477654531286961279783742930067138539333317955805244317240101473224530674619050613273301792933504858743981069289552886072184194235120081510897271188377471763578038046905620509385065
        else
          if i < 15 then
            9373033937079467040358908027024527491352763868601525938670244246030042115184315679968631902108714236214187724989147652309172860908452866370547876994002911092838431669853261950182904300007175816378488769355
          else
            if i < 16 then
              30824662021794313148437083558271944716135709750139985269375258343379343160121176756706664042578374408895837844089897449491044541536206383840111746031466664076031317488557739890339176889942603289248170968053
            else
              452948127447234758835704064048066181772306180382270869703608377661292079775395452443208042910669170226649458641470087655012462304458698032237291268092625465883655864099416633747233189866641363772969670727985003215
      else
        if i < 20 then
          if i < 18 then
            24806563953300745277949984466285278118795015943242737600244672873222507996063671992157799220991868127988591627397598960188251899369267982415879057203775064529347651802044812581085730611564324915540244769133784915
          else
            if i < 19 then
              359831260156908212495675281620954825203198001042456102948742985391150231551633771908682348426105810970251643179153499997124479329735204788446409509625071383500494523945841
            else
              466459131954404753631892291015664201732496924676620590185635751709648150272656330358403397930875716111037943751183853723468144636961607729185397589525366870678414109979481246185133964228194250877827233
        else
          if i < 21 then
            723951092993716347050569344417536919226127308936073533160669477701283398138199584088835241886782791577648471129957955805356098162436091074210507834449946943522693343861231853077034160805953975409570612638240135813064633466696377977
          else
            if i < 22 then
              10006085407611839749247841921270491802628801201966755599202793682443017054178778484046355763914787365296217286242074126321126439796945342052724330696996386055563883729110117388341028061010390536808559789303884494886458558963010250453
            else
              105017591628910598542160919212303403616708978761837101625503814325196483657984385196640929542935713122827869424713135400099030639907716892727441848850809580994528127569755341120027928685428526327
  else
    if i < 35 then
      if i < 29 then
        if i < 26 then
          if i < 24 then
            455583039230789832980689454383954271892169561071528264387590772786294540061574629394625789447174207668284173972722867606810792552017032470290263271726848054348476321548036613061260030339853430237729131098807698619886405996763021651174955
          else
            if i < 25 then
              270132429268912819523167792060828807494629166739202224574996967749536785377756084027891815034051320575783235556772582659488450472942896048370947758892481903524959812059573743
            else
              19318412373059923444959943193495400086965716317876359270068525615019746482022664131608470183107679276646255315956089404575703542884639417516403577506021315704100687598838909531310740613212651611
        else
          if i < 27 then
            251583525652055715400328478428099516183748884956178352811949795953492670187622785900638299843526089671224897173860111225449575970188713782752238051974998996528426918612737986693973
          else
            if i < 28 then
              67474247621579427502517887962509878770705185235453458057319344645545519132295187842444553768745552032639941633871953357960819708784229617092192102327658487366809966769793864040450149
            else
              527949782286672049643968683613416973582185814876780703842329102988458364756822525731509249210512120183674353311800045972212772635812363724942311200261008686460021098083454334963190377273263880789415
      else
        if i < 32 then
          if i < 30 then
            683965100086162810819875883554198423115758720559299519761735068717386565932823598780580883183118153523796198731227536103043468834517247585302796533000102597868744713910510204173110030445384320678946558928829520232524327203
          else
            if i < 31 then
              47531749872862677358725758809820820359031903903490200211343054350286266050529810730008993513928403051910221536640894136296881272887855068734998256678501831801594718757150302565
            else
              30685949479944922449494630874929281804721757677955537478119697245908010281237597175896794614217757604592643317434649992075335817857363592858293824346353772507943981766565171885304098431852494149900573781913309168848591
        else
          if i < 33 then
            3078660973263488480728052691371034801009560618681478737125322197730828003948183978826307269023997733501630415263514851247741239507110964424751009614544257323673635094711306875254755220212428125349499775342440673977461073127095217879024913793942364098701045
          else
            if i < 34 then
              448825001606544693152635339267699553773628216411144087050659481446885092355344389489111470754226543604786263697896085910544171556068012184892501945848279442510330050023197
            else
              244742967348722471453327549504451378599064735148198455413109622104503628657103910143178174386604974734279604138995307421555241784760416442140338621741088816387405876789975894797
    else
      if i < 41 then
        if i < 38 then
          if i < 36 then
            249851460150184344176926545740811981431754450754150682173030522993565536490755736880723513315140204986023714619911752034673697372179383936611262252032759723637018709994326246867530882050512793466430326408157246977084601395
          else
            if i < 37 then
              31780690092517754801822824195006290681941442812418138097861070383235064462477012540128847474356654394702290662700245675431607240270947698523305517490333783682704453125666667937404869342591
            else
              3973501776346700937055564684042530204919528061156219989207320080312609064651037659206689399459301670108413156571451307577793088235128002573216361040375686167815049357874774528824559930511712277392677684789387
        else
          if i < 39 then
            237253733996268454751094656496470478255058523761621198043488535492135079922412735827415679543685988029004750162240631024411985315761740540149151312809058733952108971173576212953008168771045073226472171240924331162974498953
          else
            if i < 40 then
              11727406764174966890544990718962157897876970900428123161768506710171991486931724852386692785086220420429794145589396977343963979508793911332289355961117840858611564290045161199439196731323277472069785245133
            else
              271425240122727301711062306127753892739022344739633182245113029111688623148404040549888896697524131073349250499007668858773779201837479268257994099932645926112970461054776582802737204400757425828159973733
      else
        if i < 44 then
          if i < 42 then
            217037130919862103674085385758079291336958008855653374532787728471351884610187074405815829925633354985989744557823070253293753417158551767482626513230816572144195
          else
            if i < 43 then
              24935690722977835624531714087061147650012090037726637344084018079094993771990791099518090015837873851109239806365426891748832048823926313523824658596351043957384517740003
            else
              1513577261329868304721846278109209672319323630627587895336976366092294447682304048431607253633033724348511580571521014238068354665204605745957235173451364853401975502582314369368502515
        else
          if i < 45 then
            1033706241122825500629474396477797723553286541498930699136522936621383788386198203203773794397903727577970513123830450840023853364256774448729836176334133006724673714112070514622017236741866655107856211234569381555
          else
            if i < 46 then
              75477333290448285485873196718428575905501794327419575294927479794773576677440672156150694568313962835541765141471419766773013062839721537285355996241495919071472375927264189523915090442390311037606829391862721687
            else
              1688383134695778864856592977974479743653538066309221694956710093431954653758573713499070108123254800393253395212521845999618627387669865240533240265132508098035555421344399051842046437660800858182999246925877832165708668804764168678007769845129770248788082548106667484083612299275020761458296603060387957876722863052282467637171772717120805904487331915

private def bank1 (i : Nat) : Nat :=
  if i < 23 then
    if i < 11 then
      if i < 5 then
        if i < 2 then
          if i < 1 then
            991
          else
            887
        else
          if i < 3 then
            1
          else
            if i < 4 then
              1
            else
              89
      else
        if i < 8 then
          if i < 6 then
            173
          else
            if i < 7 then
              79
            else
              67
        else
          if i < 9 then
            14893
          else
            if i < 10 then
              1
            else
              1
    else
      if i < 17 then
        if i < 14 then
          if i < 12 then
            1
          else
            if i < 13 then
              1
            else
              83
        else
          if i < 15 then
            1
          else
            if i < 16 then
              1
            else
              53
      else
        if i < 20 then
          if i < 18 then
            113
          else
            if i < 19 then
              1
            else
              1
        else
          if i < 21 then
            21733
          else
            if i < 22 then
              71
            else
              317
  else
    if i < 35 then
      if i < 29 then
        if i < 26 then
          if i < 24 then
            1
          else
            if i < 25 then
              83779
            else
              4897
        else
          if i < 27 then
            59
          else
            if i < 28 then
              227
            else
              379
      else
        if i < 32 then
          if i < 30 then
            67
          else
            if i < 31 then
              66427
            else
              157
        else
          if i < 33 then
            211
          else
            if i < 34 then
              67
            else
              1
    else
      if i < 41 then
        if i < 38 then
          if i < 36 then
            1
          else
            if i < 37 then
              1
            else
              1
        else
          if i < 39 then
            59
          else
            if i < 40 then
              53
            else
              1
      else
        if i < 44 then
          if i < 42 then
            1
          else
            if i < 43 then
              53
            else
              1
        else
          if i < 45 then
            1
          else
            if i < 46 then
              1
            else
              197

def reject (p : Nat) : Bool :=
  p == 23 || p == 137 || p == 547 ||
  bad p 307444891294245705 ||
  bad p (bank0 ((p/1)%47)) ||
  bad p (bank1 ((p/32)%47))

theorem reject_false {p : Nat} (hp : p.Prime) (h23 : p ≠ 23) (h137 : p ≠ 137)
    (h547 : p ≠ 547) : reject p = false := by
  simp [reject,h23,h137,h547,bad_false hp]

end ElevenScreen

end

section

/- Prefixes below 32 in a support with a single reserved prime label. -/

namespace Search243.OneRouting
open Finset Search243.LockCheck.Family


abbrev base : List ℕ := [31,19,13,11,7,5]
abbrev with17 : List ℕ := [31,19,17,13,11,7,5]

end Search243.OneRouting

end

section

/- Kernel certificate for all successor supports with one reserved prime
of unit ternary valuation when the initial support contains 17. -/

namespace Search243.OneLock.FirstHas17
open Finset
abbrev o := fastOps ElevenScreen.reject (2^90) 1
abbrev s := OneCache.fromPrefix
abbrev D (X Z : List ℕ) (N : ℕ) : Prop := Block o (s X Z) N

private theorem skip {b : Bool} {P : Prop} (no : b=false) (yes : b=true) : P := by
  rw [no] at yes
  contradiction


/-- A verified exclusion at a concrete prefix state and lower cutoff. -/
private structure Checked (state : OneCache.State) (cutoff : ℕ) : Type where
  exclusion : Block o state cutoff

private abbrev t0 : OneCache.State := ⟨121920613861294080,121930091011543815,[1087,151,61,13],0,false⟩

private abbrev t1 : OneCache.State := ⟨186466821199626240,186540700416004935,[1663,151,61,17],0,false⟩

private abbrev t2 : OneCache.State := ⟨8658545188585508784046080,8659894210498268784941895,[8191,4831,1951,17,13],0,false⟩

private abbrev t3 : OneCache.State := ⟨1056951316966004490240,1057245050726195676345,[4831,1951,17,13],0,false⟩

private abbrev t4 : OneCache.State := ⟨218739924868792320,218846005118235495,[1951,151,17,13],0,false⟩

private abbrev t5 : OneCache.State := ⟨112059387740160,112171196882745,[151,61,17,13],0,false⟩

private abbrev t6 : OneCache.State := ⟨53038675466869800960,53039561361508436715,[541,487,19,13],0,false⟩

private abbrev t7 : OneCache.State := ⟨7595665760667488977283973120,7595901884352856131593200665,[15583,8191,607,271,13],0,false⟩

private abbrev t8 : OneCache.State := ⟨7984612197847459216238837760,7984885373008030308132466155,[16381,607,487,271,13],0,false⟩

private abbrev t9 : OneCache.State := ⟨9467287714014714187292344320,9467702130513092770579139865,[19423,8191,487,271,13],0,false⟩

private abbrev t10 : OneCache.State := ⟨487401550350839898439680,487447980770894958069255,[8191,607,487,271,13],0,false⟩

private abbrev t11 : OneCache.State := ⟨59497259564311511040,59510191767903181305,[607,487,271,13],0,false⟩

private abbrev t12 : OneCache.State := ⟨97857334809722880,98039854642344615,[487,271,19,13],0,false⟩

private abbrev t13 : OneCache.State := ⟨1814374166172521188577771520,1814434354582926555362398515,[6343,4327,607],0,false⟩

private abbrev t14 : OneCache.State := ⟨38381376358643076824655483371520,38381671589059772493879767863455,[16381,4327,607,61,13],0,false⟩

private abbrev t15 : OneCache.State := ⟨4619292351363160678981256348235202560,4619326536839269945697396929259514795,[101503,19423,8191,4327],0,false⟩

private abbrev t16 : OneCache.State := ⟨5119794570785962156237678334737121280,5119837391219517730125246070940018265,[112501,19423,8191,61],0,false⟩

private abbrev t17 : OneCache.State := ⟨5964886970738810258861042245388206080,5964944371201441839674724027023574315,[131071,19423,8191,4327,61,13],0,false⟩

private abbrev t18 : OneCache.State := ⟨45508476034079057761085832560640,45509261172963064596094666455765,[19423,8191,4327,61,13],0,false⟩

private abbrev t19 : OneCache.State := ⟨2342899301589737322955407360,2343060349738097338006212555,[8191,4327,607,61,13],0,false⟩

private abbrev t20 : OneCache.State := ⟨285998449901090981806080,286053027681369471127605,[4327,607,61,13],0,false⟩

private abbrev t21 : OneCache.State := ⟨66080972712821391360,66108857795555690115,[607,541,61,13],0,false⟩

private abbrev t22 : OneCache.State := ⟨108685810382929920,108910803617060445,[541,61,19,13],0,false⟩

private abbrev t23 : OneCache.State := ⟨200527325429760,201313869902145,[271,61,19,13],0,false⟩

private abbrev t24 : OneCache.State := ⟨737232814080,742855608495,[61,19,17,13],0,false⟩

private abbrev t25 : OneCache.State := ⟨715404494640418652160,715438916879454302535,[6967,991,127,19],0,false⟩

private abbrev t26 : OneCache.State := ⟨813967685635654287360,814020998148906883335,[7927,127,67,19,13],0,false⟩

private abbrev t27 : OneCache.State := ⟨13778450729676374833889280,13778568065827841905583955,[16381,991,127,67,19,13],0,false⟩

private abbrev t28 : OneCache.State := ⟨841072563159344087040,841131070498006343055,[8191,991,127,67,19,13],0,false⟩

private abbrev t29 : OneCache.State := ⟨102669990620037120,102689667989013105,[991,127,67,19,13],0,false⟩

private abbrev t30 : OneCache.State := ⟨369241029491828981760,369289972740925130895,[2143,1663,127,31,19],0,false⟩

private abbrev t31 : OneCache.State := ⟨172220629427159040,172323832356941265,[1663,127,67,31,19],0,false⟩

private abbrev t32 : OneCache.State := ⟨103497974415360,103622268404655,[127,67,31,19,13],0,false⟩

private abbrev t33 : OneCache.State := ⟨808577925120,815923373265,[67,31,19,13],0,false⟩

private abbrev t34 : OneCache.State := ⟨21794161175690911849527065640467679978455040,21794173265503258001666173510528772422192635,[63463,13183,8191,4327,127,19],0,false⟩

private abbrev t35 : OneCache.State := ⟨11798031397475216937015738704961990436588659671040,11798088821250506610849029203601175782048434651245,[262111,131071,13183,7933,4327,127,19],0,false⟩

private abbrev t36 : OneCache.State := ⟨45011412668917168756164306498603613861969920,45011803477345500993277768592699946900543795,[131071,13183,8191,7933,4327,127,19],0,false⟩

private abbrev t37 : OneCache.State := ⟨343409825660073614167513324726895247360,343415427343542820252212683146538493645,[13183,8191,7933,4327,127,19],0,false⟩

private abbrev t38 : OneCache.State := ⟨26047468572517719521200949994455040,26049869327432513104165416304827315,[8191,7933,4327,127,103,19],0,false⟩

private abbrev t39 : OneCache.State := ⟨3179622628481166933740350341120,3180303910075999646461410853965,[7933,4327,127,103,19],0,false⟩

private abbrev t40 : OneCache.State := ⟨400759091061402436821319680,400895488475482118550537105,[4327,3967,127,103,19],0,false⟩

private abbrev t41 : OneCache.State := ⟨92596832500324038082560,92649754674250547388615,[3967,541,127,103,19],0,false⟩

private abbrev t42 : OneCache.State := ⟨23335895287380049920,23355118395324060345,[541,127,103,31,19],0,false⟩

private abbrev t43 : OneCache.State := ⟨25968115387544748687360,25968517290513954321165,[991,607,271,127,103],0,false⟩

private abbrev t44 : OneCache.State := ⟨250232005888804641444986880,250250268143316294203284935,[7873,1213,271,103],0,false⟩

private abbrev t45 : OneCache.State := ⟨3432294819419164239002452623360,3432301878939283290333200342535,[13183,8191,1213,271,127,31],0,false⟩

private abbrev t46 : OneCache.State := ⟨4264855410476695127680383713280,4264927336638428246904965092245,[16381,1213,271,127,103,31],0,false⟩

private abbrev t47 : OneCache.State := ⟨236258581599898751227494823876362240,236261146494969079938152055699357015,[34687,26161,8191,1213,31],0,false⟩

private abbrev t48 : OneCache.State := ⟨6810960032284904036770491924480,6811230331102980365501543970345,[26161,8191,1213,271,31],0,false⟩

private abbrev t49 : OneCache.State := ⟨260337895890409908904919040,260358179393103488609057145,[8191,1213,271,127,103,31],0,false⟩

private abbrev t50 : OneCache.State := ⟨31779528306934803333120,31785884433293064169095,[1213,271,127,103,31],0,false⟩

private abbrev t51 : OneCache.State := ⟨26177535672928174080,26204356499004999315,[607,271,127,103,31],0,false⟩

private abbrev t52 : OneCache.State := ⟨43055157356789760,43170274298196045,[271,127,103,31,19],0,false⟩

private abbrev t53 : OneCache.State := ⟨158291019694080,159299905159395,[127,103,31,19,17],0,false⟩

private abbrev t54 : OneCache.State := ⟨1236648591360,1254329961885,[103,31,19,17],0,false⟩

private abbrev t55 : OneCache.State := ⟨11890851840,12177960795,[31,19,17,13],0,false⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p0 : Checked t0 1088 :=
  ⟨blockTape _ _ 7 0x4165 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p1 : Checked t1 1664 :=
  ⟨blockTape _ _ 31 0x402405999990165909406641906425026409009999999999640900999990026642505966664442459999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p2 : Checked t2 8192 :=
  ⟨blockTape _ _ 40 0x42400265995990099090940996664190651009990264999664194409641966642500991991025499999090990966666590240990909999909026424199990009999910099910642410266599990259041999999991101966409099599901999010666666664242642409990264090999999090902640909999900999024266426666402664024999902640966419096649990649990909091066664096419416666640990252664259916665990959 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p3 : Checked t3 8192 :=
  ⟨blockTape _ _ 14 0x1090900995999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p4 : Checked t3 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p2.exclusion) p3.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p5 : Checked t3 4832 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p4.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p6 : Checked t4 4832 :=
  ⟨blockTape _ _ 12 0x109026424099999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p7 : Checked t4 4831 :=
  ⟨blockSplit (L:=4831) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p5.exclusion) p6.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p8 : Checked t4 4125 :=
  ⟨blockJump (M:=4831) (by decide +kernel) p7.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p9 : Checked t4 1952 :=
  ⟨blockJump (M:=4125) (by decide +kernel) p8.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p10 : Checked t5 1952 :=
  ⟨blockTape _ _ 9 0x424242665 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p11 : Checked t5 1951 :=
  ⟨blockSplit (L:=1951) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p9.exclusion) p10.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p12 : Checked t5 1664 :=
  ⟨blockJump (M:=1951) (by decide +kernel) p11.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p13 : Checked t5 1663 :=
  ⟨blockSplit (L:=1663) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p1.exclusion) p12.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p14 : Checked t5 1088 :=
  ⟨blockJump (M:=1663) (by decide +kernel) p13.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p15 : Checked t5 1087 :=
  ⟨blockSplit (L:=1087) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p0.exclusion) p14.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p16 : Checked t5 152 :=
  ⟨blockJump (M:=1087) (by decide +kernel) p15.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p17 : Checked t6 542 :=
  ⟨blockTape _ _ 20 0x4241940910966659902424999640926440666509999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p18 : Checked t7 15584 :=
  ⟨blockTape _ _ 21 0x40266502640266502406666459999090644266402659990642664259026509999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p19 : Checked t8 16382 :=
  ⟨blockTape _ _ 16 0x42500996590259042665990909099019999499 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p20 : Checked t9 28183 :=
  ⟨blockTape _ _ 42 0x100999419026425090266666409099901994092642426666402640266665091646640966666425090266642509026666409240999942409641990926642426424925999024096666642409902664909102666665091909419042659904090099665999964026640994241991094196664250959999642540990919909190259665999094442419909424066659999640264249966664099009966640990990996664250264065999009999090259966 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p21 : Checked t9 19424 :=
  ⟨blockJump (M:=28183) (by decide +kernel) p20.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p22 : Checked t10 19424 :=
  ⟨blockTape _ _ 12 0x109090266649 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p23 : Checked t10 19423 :=
  ⟨blockSplit (L:=19423) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p21.exclusion) p22.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p24 : Checked t10 16382 :=
  ⟨blockJump (M:=19423) (by decide +kernel) p23.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p25 : Checked t10 16381 :=
  ⟨blockSplit (L:=16381) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p19.exclusion) p24.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p26 : Checked t10 15584 :=
  ⟨blockJump (M:=16381) (by decide +kernel) p25.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p27 : Checked t10 15583 :=
  ⟨blockSplit (L:=15583) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p18.exclusion) p26.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p28 : Checked t10 8192 :=
  ⟨blockJump (M:=15583) (by decide +kernel) p27.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p29 : Checked t11 8192 :=
  ⟨blockTape _ _ 10 0x109024999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p30 : Checked t11 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p28.exclusion) p29.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p31 : Checked t11 608 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p30.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p32 : Checked t12 608 :=
  ⟨blockTape _ _ 5 0x425 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p33 : Checked t12 607 :=
  ⟨blockSplit (L:=607) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p31.exclusion) p32.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p34 : Checked t12 542 :=
  ⟨blockJump (M:=607) (by decide +kernel) p33.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p35 : Checked t12 541 :=
  ⟨blockSplit (L:=541) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p17.exclusion) p34.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p36 : Checked t12 488 :=
  ⟨blockJump (M:=541) (by decide +kernel) p35.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p37 : Checked t13 6344 :=
  ⟨blockTape _ _ 6 0x1095 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p38 : Checked t14 16382 :=
  ⟨blockTape _ _ 33 0x424265090909424265999091425664242649424265906510666666424250902566599090996412642426642464999910259909099664199009966424099099940995991119999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p39 : Checked t15 101504 :=
  ⟨blockTape _ _ 12 0x425026499099 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p40 : Checked t16 112502 :=
  ⟨blockTape _ _ 19 0x102641019999902419990919909249990199244242656664259 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p41 : Checked t17 131072 :=
  ⟨blockTape _ _ 37 0x424199064025999016646664099242426509242499064250265990259990264242466642424664246664246645990644024265659996642426426424264266406591026599065092424249909996409942424265096666640964251999910926424909246664249092466424919990919909249916641910095966644090996599990906644409909099941645090665990942419964241999966640919999991424964999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p42 : Checked t18 131072 :=
  ⟨blockTape _ _ 17 0x1009990909909026640990425999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p43 : Checked t18 131071 :=
  ⟨blockSplit (L:=131071) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p41.exclusion) p42.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p44 : Checked t18 112502 :=
  ⟨blockJump (M:=131071) (by decide +kernel) p43.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p45 : Checked t18 112501 :=
  ⟨blockSplit (L:=112501) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p40.exclusion) p44.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p46 : Checked t18 101504 :=
  ⟨blockJump (M:=112501) (by decide +kernel) p45.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p47 : Checked t18 101503 :=
  ⟨blockSplit (L:=101503) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p39.exclusion) p46.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p48 : Checked t18 19424 :=
  ⟨blockJump (M:=101503) (by decide +kernel) p47.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p49 : Checked t19 19424 :=
  ⟨blockTape _ _ 16 0x10925090664009999659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p50 : Checked t19 19423 :=
  ⟨blockSplit (L:=19423) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p48.exclusion) p49.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p51 : Checked t19 16382 :=
  ⟨blockJump (M:=19423) (by decide +kernel) p50.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p52 : Checked t19 16381 :=
  ⟨blockSplit (L:=16381) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p38.exclusion) p51.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p53 : Checked t19 8192 :=
  ⟨blockJump (M:=16381) (by decide +kernel) p52.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p54 : Checked t20 8192 :=
  ⟨blockTape _ _ 5 0x425 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p55 : Checked t20 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p53.exclusion) p54.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p56 : Checked t20 6344 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p55.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p57 : Checked t20 6343 :=
  ⟨blockSplit (L:=6343) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p37.exclusion) p56.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p58 : Checked t20 4328 :=
  ⟨blockJump (M:=6343) (by decide +kernel) p57.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p59 : Checked t21 4328 :=
  ⟨blockTape _ _ 23 0x402664090099025909499094196409666659999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p60 : Checked t21 4327 :=
  ⟨blockSplit (L:=4327) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p58.exclusion) p59.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p61 : Checked t21 608 :=
  ⟨blockJump (M:=4327) (by decide +kernel) p60.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p62 : Checked t22 608 :=
  ⟨blockTape _ _ 10 0x42409665 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p63 : Checked t22 607 :=
  ⟨blockSplit (L:=607) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p61.exclusion) p62.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p64 : Checked t22 542 :=
  ⟨blockJump (M:=607) (by decide +kernel) p63.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p65 : Checked t23 542 :=
  ⟨blockTape _ _ 20 0x40264240240966659999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p66 : Checked t23 541 :=
  ⟨blockSplit (L:=541) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p64.exclusion) p65.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p67 : Checked t23 488 :=
  ⟨blockJump (M:=541) (by decide +kernel) p66.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p68 : Checked t23 487 :=
  ⟨blockSplit (L:=487) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p36.exclusion) p67.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p69 : Checked t23 272 :=
  ⟨blockJump (M:=487) (by decide +kernel) p68.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p70 : Checked t24 272 :=
  ⟨blockTape _ _ 12 0x102499090264999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p71 : Checked t24 271 :=
  ⟨blockSplit (L:=271) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p69.exclusion) p70.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p72 : Checked t24 152 :=
  ⟨blockJump (M:=271) (by decide +kernel) p71.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p73 : Checked t24 151 :=
  ⟨blockSplit (L:=151) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p16.exclusion) p72.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p74 : Checked t24 62 :=
  ⟨blockJump (M:=151) (by decide +kernel) p73.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p75 : Checked t25 6968 :=
  ⟨blockTape _ _ 7 0x10259 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p76 : Checked t26 7928 :=
  ⟨blockTape _ _ 8 0x1090965 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p77 : Checked t27 16382 :=
  ⟨blockTape _ _ 33 0x10099909902664190642490242416664259992664266406659040999909091091099966649964190259909249424909092641999090642499990909199909024999066642409991025999109902590966409644259666659090099990901999090259902509664096666659909509025664250966490642409995990256666424909999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p78 : Checked t28 16382 :=
  ⟨blockTape _ _ 28 0x424909099099902650264099064025999990066466402642424199999096409640659902641990996664425090665909501999990259102666666665 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p79 : Checked t28 16381 :=
  ⟨blockSplit (L:=16381) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p77.exclusion) p78.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p80 : Checked t28 8192 :=
  ⟨blockJump (M:=16381) (by decide +kernel) p79.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p81 : Checked t29 8192 :=
  ⟨blockTape _ _ 3 0x11 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p82 : Checked t29 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p80.exclusion) p81.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p83 : Checked t29 7928 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p82.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p84 : Checked t29 7927 :=
  ⟨blockSplit (L:=7927) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p76.exclusion) p83.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p85 : Checked t29 6968 :=
  ⟨blockJump (M:=7927) (by decide +kernel) p84.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p86 : Checked t29 6967 :=
  ⟨blockSplit (L:=6967) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p75.exclusion) p85.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p87 : Checked t29 992 :=
  ⟨blockJump (M:=6967) (by decide +kernel) p86.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p88 : Checked t30 2144 :=
  ⟨blockTape _ _ 42 0x409419011999990026664026424264241991999991009990099965064099909442591450254245999199999110996666641940940909966666419426666424242426642424266664249099090999092426424199990924246642426424264246666642441966459909099090259991190426664990906642446664242642466424942419910990906666590909911999119999999990659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p89 : Checked t31 2144 :=
  ⟨blockTape _ _ 45 0x424264199026409099409906642424909909664009999664024099999109090909999902644644459911064259999990909909025990966424664099019659019666666509099409596424909264249025906666409906444254424096666666642409509666499902640966442465909199906464909099666424264190999906416644095946646641664999999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p90 : Checked t31 2143 :=
  ⟨blockSplit (L:=2143) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p88.exclusion) p89.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p91 : Checked t31 1664 :=
  ⟨blockJump (M:=2143) (by decide +kernel) p90.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p92 : Checked t32 1664 :=
  ⟨blockTape _ _ 54 0x4490099990909099990909026664250254099094099024166666644241999109440665901964426511642402642424099999599090664191991919999966409940990909066664099025909026651099090266642509666664164099419106664196419999996666659906501966666640990900902599666659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p93 : Checked t32 1663 :=
  ⟨blockSplit (L:=1663) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p91.exclusion) p92.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p94 : Checked t32 992 :=
  ⟨blockJump (M:=1663) (by decide +kernel) p93.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p95 : Checked t32 991 :=
  ⟨blockSplit (L:=991) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p87.exclusion) p94.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p96 : Checked t32 128 :=
  ⟨blockJump (M:=991) (by decide +kernel) p95.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p97 : Checked t33 128 :=
  ⟨blockTape _ _ 23 0x4424240266664026650242665902409999642424099994240666419026564256666659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p98 : Checked t33 127 :=
  ⟨blockSplit (L:=127) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p96.exclusion) p97.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p99 : Checked t33 68 :=
  ⟨blockJump (M:=127) (by decide +kernel) p98.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p100 : Checked t34 63464 :=
  ⟨blockTape _ _ 10 0x41902664242599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p101 : Checked t35 262112 :=
  ⟨blockTape _ _ 35 0x424264244664509640990099994254666641940964250645094099650909096642425999999919902642426442426640994259999090266444242499092424266659919910959990942599999091199094242440996664244664424265666409666642426502596424644199026664241999091090996664409905909099506442665999666409906459906466464250596599990900996640994099642509099599902650265999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p102 : Checked t36 262112 :=
  ⟨blockTape _ _ 23 0x4240990902666409900266666642424240999902640266409902640664191999999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p103 : Checked t36 262111 :=
  ⟨blockSplit (L:=262111) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p101.exclusion) p102.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p104 : Checked t36 131072 :=
  ⟨blockJump (M:=262111) (by decide +kernel) p103.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p105 : Checked t37 131072 :=
  ⟨blockTape _ _ 12 0x10909066424099999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p106 : Checked t37 131071 :=
  ⟨blockSplit (L:=131071) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p104.exclusion) p105.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p107 : Checked t37 126927 :=
  ⟨blockJump (M:=131071) (by decide +kernel) p106.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p108 : Checked t37 63464 :=
  ⟨blockJump (M:=126927) (by decide +kernel) p107.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p109 : Checked t37 63463 :=
  ⟨blockSplit (L:=63463) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p100.exclusion) p108.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p110 : Checked t37 13184 :=
  ⟨blockJump (M:=63463) (by decide +kernel) p109.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p111 : Checked t38 13184 :=
  ⟨blockTape _ _ 31 0x11025909409902650099909026424502659999999666409942502659090909924244266665091901964199901994424266590906642419990264241999906440256599996666599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p112 : Checked t38 13183 :=
  ⟨blockSplit (L:=13183) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p110.exclusion) p111.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p113 : Checked t38 8192 :=
  ⟨blockJump (M:=13183) (by decide +kernel) p112.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p114 : Checked t39 8192 :=
  ⟨blockTape _ _ 4 0x109 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p115 : Checked t39 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p113.exclusion) p114.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p116 : Checked t39 7934 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p115.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p117 : Checked t40 7934 :=
  ⟨blockTape _ _ 9 0x10241999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p118 : Checked t40 7933 :=
  ⟨blockSplit (L:=7933) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p116.exclusion) p117.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p119 : Checked t40 4328 :=
  ⟨blockJump (M:=7933) (by decide +kernel) p118.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p120 : Checked t41 4328 :=
  ⟨blockTape _ _ 8 0x4240999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p121 : Checked t41 4327 :=
  ⟨blockSplit (L:=4327) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p119.exclusion) p120.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p122 : Checked t41 3968 :=
  ⟨blockJump (M:=4327) (by decide +kernel) p121.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p123 : Checked t42 3968 :=
  ⟨blockTape _ _ 10 0x102642409999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p124 : Checked t42 3967 :=
  ⟨blockSplit (L:=3967) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p122.exclusion) p123.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p125 : Checked t42 2427 :=
  ⟨blockJump (M:=3967) (by decide +kernel) p124.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p126 : Checked t42 542 :=
  ⟨blockJump (M:=2427) (by decide +kernel) p125.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p127 : Checked t43 992 :=
  ⟨blockTape _ _ 24 0x10919090240999994090942509149999999009641942490909926501990666666665 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p128 : Checked t44 7874 :=
  ⟨blockTape _ _ 11 0x424419665 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p129 : Checked t45 13184 :=
  ⟨blockTape _ _ 21 0x4090906666424924249924249244910966642599064564416425999090099990265914099906666659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p130 : Checked t46 16382 :=
  ⟨blockTape _ _ 45 0x4099244099990642642426419016666664190990909906404099666666642426419006599990664099040959999109026644099902640959096666406640909066659909409644166666425106599990259090909665094099641901994259964191025999111096665199999090965909419090666599991026659990264642590966406646419640425999666519 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p131 : Checked t47 34688 :=
  ⟨blockTape _ _ 31 0x442642419900659919990640099999002641900990909996642599992499902642510642419999059094190906641926599964099025909424242664242642419999090665199999110659999909099090266409906466664164250901966664250641966419996424640990664109641946666640991906599091095991999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p132 : Checked t48 34688 :=
  ⟨blockTape _ _ 44 0x106500999640266409026666409909099019904264409990640199666666664240199990099904196419019990265102495991090099665666440265902650906659909099419106665906466659026509066590644199966666664109642409966641659999940640990646666509999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p133 : Checked t48 34687 :=
  ⟨blockSplit (L:=34687) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p131.exclusion) p132.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p134 : Checked t48 26162 :=
  ⟨blockJump (M:=34687) (by decide +kernel) p133.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p135 : Checked t49 26162 :=
  ⟨blockTape _ _ 15 0x40964194402666599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p136 : Checked t49 26161 :=
  ⟨blockSplit (L:=26161) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p134.exclusion) p135.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p137 : Checked t49 16382 :=
  ⟨blockJump (M:=26161) (by decide +kernel) p136.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p138 : Checked t49 16381 :=
  ⟨blockSplit (L:=16381) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p130.exclusion) p137.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p139 : Checked t49 13184 :=
  ⟨blockJump (M:=16381) (by decide +kernel) p138.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p140 : Checked t49 13183 :=
  ⟨blockSplit (L:=13183) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p129.exclusion) p139.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p141 : Checked t49 8192 :=
  ⟨blockJump (M:=13183) (by decide +kernel) p140.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p142 : Checked t50 8192 :=
  ⟨blockTape _ _ 8 0x10264259 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p143 : Checked t50 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p141.exclusion) p142.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p144 : Checked t50 7874 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p143.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p145 : Checked t50 7873 :=
  ⟨blockSplit (L:=7873) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p128.exclusion) p144.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p146 : Checked t50 1214 :=
  ⟨blockJump (M:=7873) (by decide +kernel) p145.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p147 : Checked t51 1214 :=
  ⟨blockTape _ _ 11 0x10909026665 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p148 : Checked t51 1213 :=
  ⟨blockSplit (L:=1213) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p146.exclusion) p147.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p149 : Checked t51 992 :=
  ⟨blockJump (M:=1213) (by decide +kernel) p148.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p150 : Checked t51 991 :=
  ⟨blockSplit (L:=991) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p127.exclusion) p149.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p151 : Checked t51 608 :=
  ⟨blockJump (M:=991) (by decide +kernel) p150.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p152 : Checked t52 608 :=
  ⟨blockTape _ _ 13 0x1091090266599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p153 : Checked t52 607 :=
  ⟨blockSplit (L:=607) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p151.exclusion) p152.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p154 : Checked t52 542 :=
  ⟨blockJump (M:=607) (by decide +kernel) p153.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p155 : Checked t52 541 :=
  ⟨blockSplit (L:=541) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p126.exclusion) p154.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p156 : Checked t52 272 :=
  ⟨blockJump (M:=541) (by decide +kernel) p155.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p157 : Checked t53 272 :=
  ⟨blockTape _ _ 17 0x4026642426409909025666665 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p158 : Checked t53 271 :=
  ⟨blockSplit (L:=271) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p156.exclusion) p157.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p159 : Checked t53 128 :=
  ⟨blockJump (M:=271) (by decide +kernel) p158.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p160 : Checked t54 128 :=
  ⟨blockTape _ _ 44 0x4009999102640242664240990099999959026440266664099009990900266590901990264250264090266666666402664250640266664190909905926664409909026666409906425991095991459999996666424025999064099002666656425091009900999996659666659999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p161 : Checked t54 127 :=
  ⟨blockSplit (L:=127) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p159.exclusion) p160.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p162 : Checked t54 104 :=
  ⟨blockJump (M:=127) (by decide +kernel) p161.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p163 : Checked t55 104 :=
  ⟨blockTape _ _ 14 0x424400999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p164 : Checked t55 103 :=
  ⟨blockSplit (L:=103) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p162.exclusion) p163.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p165 : Checked t55 68 :=
  ⟨blockJump (M:=103) (by decide +kernel) p164.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p166 : Checked t55 67 :=
  ⟨blockSplit (L:=67) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p99.exclusion) p165.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p167 : Checked t55 62 :=
  ⟨blockJump (M:=67) (by decide +kernel) p166.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p168 : Checked t55 61 :=
  ⟨blockSplit (L:=61) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p74.exclusion) p167.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p169 : Checked t55 32 :=
  ⟨blockJump (M:=61) (by decide +kernel) p168.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
theorem certified : Block o (s OneRouting.with17 [11]) 32 := p169.exclusion

end Search243.OneLock.FirstHas17

end

section

/- Kernel certificate for all successor supports with one reserved prime
of unit ternary valuation when 11 is reserved and the initial support omits 17. -/

namespace Search243.OneLock.FirstNoEleven
open Finset
abbrev o := fastOps ElevenScreen.reject (2^90) 1
abbrev s := OneCache.fromPrefix
abbrev D (X Z : List ℕ) (N : ℕ) : Prop := Block o (s X Z) N

private theorem skip {b : Bool} {P : Prop} (no : b=false) (yes : b=true) : P := by
  rw [no] at yes
  contradiction


/-- A verified exclusion at a concrete prefix state and lower cutoff. -/
private structure Checked (state : OneCache.State) (cutoff : ℕ) : Type where
  exclusion : Block o state cutoff

private abbrev t0 : OneCache.State := ⟨1724818096096542720,1725195498807775995,[311,73,61,47],0,false⟩

private abbrev t1 : OneCache.State := ⟨20632025691701006114488320,20632250565886686587115255,[6343,1531,73,47],0,false⟩

private abbrev t2 : OneCache.State := ⟨24690784844166777809141760,24691693842920674425790935,[7591,1531,61,47],0,false⟩

private abbrev t3 : OneCache.State := ⟨106046113418268767059962389027880960,106046739492044641137898786626185295,[131071,30367,8191,1531,61,47],0,false⟩

private abbrev t4 : OneCache.State := ⟨809067637773656975249957191680,809078587117246691776966580145,[30367,8191,1531,61,47],0,false⟩

private abbrev t5 : OneCache.State := ⟨109063231502877045996336450675671040,109063974744823202403191523862165935,[131071,31231,8191,1531,73,47,13],0,false⟩

private abbrev t6 : OneCache.State := ⟨832086421988502853365604024320,832098440881836580198453691985,[31231,8191,1531,73,47,13],0,false⟩

private abbrev t7 : OneCache.State := ⟨1041813122612654187308164055040,1041834886292544452483114044305,[39103,8191,1531,73,61],0,false⟩

private abbrev t8 : OneCache.State := ⟨26642111359775321893109760,26643349264571630117461935,[8191,1531,73,61,47,13],0,false⟩

private abbrev t9 : OneCache.State := ⟨3252210859347573473280,3252759036084926152785,[1531,73,61,47,13],0,false⟩

private abbrev t10 : OneCache.State := ⟨331856921563299767236543119360,331860596111044881575561451585,[11467,8191,1663,383,73],0,false⟩

private abbrev t11 : OneCache.State := ⟨28937645758920454066667520,28940489762888713837582755,[8191,1663,383,73,61,47],0,false⟩

private abbrev t12 : OneCache.State := ⟨3532427460805719490560,3533205928810732979805,[1663,383,73,61,47],0,false⟩

private abbrev t13 : OneCache.State := ⟨31459798965935737782927360,31465378633271218683682635,[7591,1951,383,47],0,false⟩

private abbrev t14 : OneCache.State := ⟨485409769385445547560507072330659266560,485412533440372700420236477329865879845,[98047,15607,9343,8191,47,13],0,false⟩

private abbrev t15 : OneCache.State := ⟨170085230919730669768762324878014845896622080,170085987596483953000200274198776895872069435,[262111,131071,15607,9343,383,47,13],0,false⟩

private abbrev t16 : OneCache.State := ⟨263313107271205250580316481937685493978234880,263314634383482016902664395865316173620581385,[405781,131071,9343,8191,383,47],0,false⟩

private abbrev t17 : OneCache.State := ⟨648902877089681776373314937423753379840,648908239625517254141185506135861890085,[131071,15607,9343,8191,383,47,13],0,false⟩

private abbrev t18 : OneCache.State := ⟨4950736061780409060465354442014720,4950814746400937309864008866460635,[15607,9343,8191,383,47,13],0,false⟩

private abbrev t19 : OneCache.State := ⟨317192213081779155591065763840,317217578419999827632729471805,[9343,8191,1951,383,47,13],0,false⟩

private abbrev t20 : OneCache.State := ⟨33946084447964378808975360,33952432668307805590573635,[8191,1951,383,73,47,13],0,false⟩

private abbrev t21 : OneCache.State := ⟨4143809136714401710080,4145090058394311511485,[1951,383,73,47,13],0,false⟩

private abbrev t22 : OneCache.State := ⟨2122853041349591040,2124597672165203235,[383,73,61,47,13],0,false⟩

private abbrev t23 : OneCache.State := ⟨2697792406715105280,2701511922570375915,[487,73,47,13],1,false⟩

private abbrev t24 : OneCache.State := ⟨5528263128514560,5547252407742045,[73,61,47,13],1,false⟩

private abbrev t25 : OneCache.State := ⟨727966469963340840960,728038959626397333915,[487,191,103,47,37],0,false⟩

private abbrev t26 : OneCache.State := ⟨100273939272210651933782499655680,100274951163214394454926664240615,[7621,6007,1951,191],0,false⟩

private abbrev t27 : OneCache.State := ⟨8480855411293426226082990881148764160,8480910650391690271618570555832004015,[78691,8191,6007,1951,37],0,false⟩

private abbrev t28 : OneCache.State := ⟨107772777554178648732818976276480,107774849098266514234392377220165,[8191,6007,1951,191,103,37],0,false⟩

private abbrev t29 : OneCache.State := ⟨13155856635031573331642941440,13157715675530034700817040315,[6007,1951,191,103,37],0,false⟩

private abbrev t30 : OneCache.State := ⟨2189723141649729249607680,2190397149247550308110045,[1951,751,191,103,37],0,false⟩

private abbrev t31 : OneCache.State := ⟨1121784396336951459840,1122704843284239009795,[751,191,103,61,37],0,false⟩

private abbrev t32 : OneCache.State := ⟨1491734569597009920,1494946529006976045,[191,103,61,47,37],0,false⟩

private abbrev t33 : OneCache.State := ⟨2190985149095608320,2199371595031205595,[281,103,61,37],0,false⟩

private abbrev t34 : OneCache.State := ⟨902165934359688450838364160,902318370424516675375580835,[823,751,487,383,37],0,false⟩

private abbrev t35 : OneCache.State := ⟨30856956490613474996781866003988480,30864277592448082149292918803175365,[6007,3061,487,103,37],0,false⟩

private abbrev t36 : OneCache.State := ⟨239654414839888991201187717174043607040,239680568169745075958015503018491039495,[7621,6121,751,487],0,false⟩

private abbrev t37 : OneCache.State := ⟨14894619578425755451558562485040569892462564506337280,14894637239958255501441363812079359213523166459065015,[131071,36037,12241,8191,751,103],0,false⟩

private abbrev t38 : OneCache.State := ⟨113636929156690639126270770912479933871937290240,113637930892098599243473871505362431151995227465,[36037,12241,8191,751,103],0,false⟩

private abbrev t39 : OneCache.State := ⟨3153252931813381406467361421623839665684480,3153368229655592841897879166006116800843445,[12241,8191,751,487,103,37],0,false⟩

private abbrev t40 : OneCache.State := ⟨257576615897188482802431091457591869440,257607077008054312711206532636722228645,[8191,6121,751,487,103,37],0,false⟩

private abbrev t41 : OneCache.State := ⟨31442457995262265967093639093944320,31450015505805678514370227400405595,[6121,751,487,103,37],0,false⟩

private abbrev t42 : OneCache.State := ⟨5135978110954306757120816578560,5138051871557862851555338572195,[3061,751,487,103,37],0,false⟩

private abbrev t43 : OneCache.State := ⟨1677327926503692605199482880,1678553371956178651275837495,[1531,751,487,103,37],0,false⟩

private abbrev t44 : OneCache.State := ⟨1094861570824864624803840,1096377120807432169350645,[751,487,383,103,37],0,false⟩

private abbrev t45 : OneCache.State := ⟨53721186417957869265215245350754569745954420706519285760,53721791974665932275680786932132010161028780902196817155,[60901,16381,15583,12241,47],0,false⟩

private abbrev t46 : OneCache.State := ⟨882092319102129146254888925663435843584027137146880,882116746435459717831904023450058458170289172627655,[16381,15583,12241,823,47,37],0,false⟩

private abbrev t47 : OneCache.State := ⟨53845215425596944588871256602578186032476323840,53849993677764466017453392555403116914125460755,[15583,12241,8191,823,47,37],0,false⟩

private abbrev t48 : OneCache.State := ⟨3455160127412534945384449217311228569845760,3455688486027367388657729099364892313041485,[12241,8191,823,487,47,37],0,false⟩

private abbrev t49 : OneCache.State := ⟨282238206780961848177131940639701729280,282304426601369772784717678242373361085,[8191,6121,823,487,47,37],0,false⟩

private abbrev t50 : OneCache.State := ⟨34452906101191631857560051347619840,34465196752700497226799863049978435,[6121,823,487,47,37],0,false⟩

private abbrev t51 : OneCache.State := ⟨5627720696045676553015362846720,5630648056314408957163839740235,[3061,823,487,47,37],0,false⟩

private abbrev t52 : OneCache.State := ⟨1837923153509365301441986560,1839479926924014687083907135,[1531,823,487,47,37],0,false⟩

private abbrev t53 : OneCache.State := ⟨1199688742499585705902080,1201489174999356425267085,[823,487,383,47,37],0,false⟩

private abbrev t54 : OneCache.State := ⟨1455932939926681681920,1459889641554503554395,[487,383,103,47,37],0,false⟩

private abbrev t55 : OneCache.State := ⟨2983469139194019840,2997720003191999085,[383,103,61,47,37],0,false⟩

private abbrev t56 : OneCache.State := ⟨7769450883317760,7826945178046995,[103,61,47,37],1,false⟩

private abbrev t57 : OneCache.State := ⟨2224758711916124917601402880,2225392284314553902951387985,[3301,751,487,191,37],0,false⟩

private abbrev t58 : OneCache.State := ⟨673760966661455153725440,674157008274630082687485,[751,487,191,127,37,13],0,false⟩

private abbrev t59 : OneCache.State := ⟨895958732262573342720,897679105558761761235,[487,191,127,47,37,13],0,false⟩

private abbrev t60 : OneCache.State := ⟨1835981008734781440,1843283584309572405,[191,127,61,47,37,13],0,false⟩

private abbrev t61 : OneCache.State := ⟨9562401087160320,9650699394290955,[127,61,47,37,13],1,false⟩

private abbrev t62 : OneCache.State := ⟨74706258493440,75989759010165,[61,47,37,13],1,false⟩

private abbrev t63 : OneCache.State := ⟨21075762164472498985453486080,21076431803232940375794938385,[7933,563,127,103,73],0,false⟩

private abbrev t64 : OneCache.State := ⟨2656385450525901056901120,2656804714891332456295845,[3967,563,127,103,73],0,false⟩

private abbrev t65 : OneCache.State := ⟨5271264878387334909788160,5272756118058850624758555,[7873,563,103,73],0,false⟩

private abbrev t66 : OneCache.State := ⟨7562014432316953855984128965392465920,7562080229574956110116561793680341985,[16381,9343,9007,127,103,31],0,false⟩

private abbrev t67 : OneCache.State := ⟨8315353924048199655823348747563171840,8315472265144599500123901324068371905,[18013,9343,8191,127,103,31],0,false⟩

private abbrev t68 : OneCache.State := ⟨461605080717675122450502317506560,461637276697085410543712947541685,[9343,9007,8191,127,103,31],0,false⟩

private abbrev t69 : OneCache.State := ⟨651305798820829282361667653468160,651371531488566516878707886914485,[13183,9007,8191,127,73,31],0,false⟩

private abbrev t70 : OneCache.State := ⟨49401228672696395810199306240,49409962185281538108071598795,[9007,8191,127,103,73,31],0,false⟩

private abbrev t71 : OneCache.State := ⟨5484150607537344117473280,5485729120160046420347685,[8191,563,127,103,73,31],0,false⟩

private abbrev t72 : OneCache.State := ⟨669451978459148451840,669726421701873571035,[563,127,103,73,31],0,false⟩

private abbrev t73 : OneCache.State := ⟨14255070395165681738380738560,14255537699442239486890518915,[7873,2467,73,47],0,false⟩

private abbrev t74 : OneCache.State := ⟨14830776819557691745086996480,14831336122968548664692015805,[8191,2467,127,73,47,31],0,false⟩

private abbrev t75 : OneCache.State := ⟨1810397560981163543101440,1810686866434934521388355,[2467,127,73,47,31],0,false⟩

private abbrev t76 : OneCache.State := ⟨3099199443133462943971371393472266240,3099211344078532036205381151024668265,[16381,7933,617,127,73,47],0,false⟩

private abbrev t77 : OneCache.State := ⟨241056598699371421477074443484425765370294435840,241056939704684267905423986009186170705661351705,[524287,131071,18541,8191,7933,617,47],0,false⟩

private abbrev t78 : OneCache.State := ⟨459778973959677546457432639092303782215680,459780501337405405637416121340384504490215,[131071,18541,8191,7933,617,47],0,false⟩

private abbrev t79 : OneCache.State := ⟨554069583853752043289523317031155143802880,554072143851382237305243065070344110205415,[157951,18541,8191,7933,47],0,false⟩

private abbrev t80 : OneCache.State := ⟨3507835189511700030955754387606077440,3507873605430685701928085704239568665,[18541,8191,7933,617,47],0,false⟩

private abbrev t81 : OneCache.State := ⟨189183215915850503233510645432320,189195491366737808204955811673565,[8191,7933,617,127,73,47],0,false⟩

private abbrev t82 : OneCache.State := ⟨23093654286602844632996904960,23097972331429350287505287715,[7933,617,127,73,47],0,false⟩

private abbrev t83 : OneCache.State := ⟨2910720227703912860221440,2911631454863147647485855,[3967,617,127,73,47],0,false⟩

private abbrev t84 : OneCache.State := ⟨733548444481832878080,733963058952142084065,[617,127,73,47,31],0,false⟩

private abbrev t85 : OneCache.State := ⟨883106865201429872640,883848545869435281135,[743,127,103,73,47],0,false⟩

private abbrev t86 : OneCache.State := ⟨7979781893379806774930964480,7979902323050543006899032255,[6007,1487,127,103,73],0,false⟩

private abbrev t87 : OneCache.State := ⟨201747247200875550298360082595840,201748364782259338379304879825915,[18541,8191,1487,751,103],0,false⟩

private abbrev t88 : OneCache.State := ⟨10880554805354090729066987520,10881201919112202059182615815,[8191,1487,751,127,103,73],0,false⟩

private abbrev t89 : OneCache.State := ⟨1328192725262950528450560,1328433880980613119177465,[1487,751,127,103,73],0,false⟩

private abbrev t90 : OneCache.State := ⟨8172841132735769842066391040,8173094309351699394423151395,[6007,1523,103,73,31],0,false⟩

private abbrev t91 : OneCache.State := ⟨8287108552035004973014056960,8287384291370268189018048135,[6091,751,103,73,31],0,false⟩

private abbrev t92 : OneCache.State := ⟨4456578310951443365898393991082710212280320,4456584171594099481033986449037448217341095,[186247,131071,16381,1523,103,73],0,false⟩

private abbrev t93 : OneCache.State := ⟨5047508994595062869808378194960220904488960,5047518805181152592137066387750172831297055,[210943,131071,16381,1523,751,73,31],0,false⟩

private abbrev t94 : OneCache.State := ⟨8995007002240602952755205899552219369361370908175892480,8995009567455604188286841090894674118878625704202198655,[2979967,524287,240607,131071,16381,1523],0,false⟩

private abbrev t95 : OneCache.State := ⟨3018491138911761117151327094637331464418869903360,3018493012659403338455372522881855442989343742465,[524287,240607,131071,16381,1523,751,31],0,false⟩

private abbrev t96 : OneCache.State := ⟨5757314946959993585875181378626501969182720,5757329502084551664365838792268081113949695,[240607,131071,16381,1523,751,31],0,false⟩

private abbrev t97 : OneCache.State := ⟨23928194187059422736879826849591459840,23928354129699267537377710508289788385,[131071,16381,1523,751,103,73,31],0,false⟩

private abbrev t98 : OneCache.State := ⟨182557633873439199347532858654720,182560246963090748810779733947935,[16381,1523,751,103,73,31],0,false⟩

private abbrev t99 : OneCache.State := ⟨11143794034515883246705704960,11144633841834488053890466635,[8191,1523,751,103,73,31],0,false⟩

private abbrev t100 : OneCache.State := ⟨1360326420228989654138880,1360595024030580888034485,[1523,751,103,73,31],0,false⟩

private abbrev t101 : OneCache.State := ⟨17510892889866739767092183040,17517889635855417593133644295,[4943,3967,751,127,73],0,false⟩

private abbrev t102 : OneCache.State := ⟨70685521723053471610220681024382676656516161863680,70685594321828714129653091430903257941758205178235,[131071,63463,8191,6143,6007,127,103,73],0,false⟩

private abbrev t103 : OneCache.State := ⟨80625673215357866055407964293436490561338747125760,80625831861329800249677854965586054673167038847355,[149503,63463,8191,6143,6007,127,103],0,false⟩

private abbrev t104 : OneCache.State := ⟨113759511523039180872698908523615870244080697999360,113759956993000087316427066747862043777863151077755,[210943,63463,8191,6143,6007,127,73],0,false⟩

private abbrev t105 : OneCache.State := ⟨539287732872417233354344795413075841190461440,539292401231612745227037952185481593500913285,[63463,8191,6143,6007,127,103,73],0,false⟩

private abbrev t106 : OneCache.State := ⟨43978147969099040354829367783437175250573250312109656291409920,43978165956144009748460209740324787099054420684388074340255115,[1015423,524287,131071,74167,8191,6143,6007,103],0,false⟩

private abbrev t107 : OneCache.State := ⟨43310132485640520959549279693445472286033470069753774080,43310192851790839628864236618950710294187171931685686005,[524287,131071,74167,8191,7933,6143,6007,103],0,false⟩

private abbrev t108 : OneCache.State := ⟨82607521983414689940546569239512390682284298076160,82607794684573219684760897407242045471635138639115,[131071,74167,8191,7933,6143,6007,103],0,false⟩

private abbrev t109 : OneCache.State := ⟨630245376460378188633320382991885304888033280,630252265448293060133522269664853746989304565,[74167,8191,7933,6143,6007,103],0,false⟩

private abbrev t110 : OneCache.State := ⟨35125540519850186290028155971849477523318483599879045120,35125728608588965192611758947098254181319210179200989005,[210943,149503,131071,8191,7933,6143,6007,127],0,false⟩

private abbrev t111 : OneCache.State := ⟨166515949824835910431337966341064346572163624468480,166517630869898338378669872653267727212181538042035,[149503,131071,8191,7933,6143,6007,127,103],0,false⟩

private abbrev t112 : OneCache.State := ⟨1113789261991892594387695087362641444858757120,1113807956160734823907679930524924096587904845,[131071,8191,7933,6143,6007,127,103,73],0,false⟩

private abbrev t113 : OneCache.State := ⟨8497537704405918841458855341817027624960,8497745162245918806659596177071389526195,[8191,7933,6143,6007,127,103,73],0,false⟩

private abbrev t114 : OneCache.State := ⟨1037297083057363139826520427467898880,1037449049230364889105066069719373645,[7933,6143,6007,127,103,73],0,false⟩

private abbrev t115 : OneCache.State := ⟨10007687460293534869497295729006592655360,10008122154401061314839355487505104291345,[9343,8191,6143,6007,3967,127,103],0,false⟩

private abbrev t116 : OneCache.State := ⟨231320978155841847779544985741867919050014720,231324115927991739581171941173150458943204045,[16381,13183,6143,6007,3967,127,73],0,false⟩

private abbrev t117 : OneCache.State := ⟨14120435731647042350112622740927110184960,14121489281972513252009763822303306204945,[13183,8191,6143,6007,3967,127,73],0,false⟩

private abbrev t118 : OneCache.State := ⟨325330216699455365710582761349037845496463360,325341760860266619401843962777166248901308215,[18541,16381,6143,6007,3967,103],0,false⟩

private abbrev t119 : OneCache.State := ⟨1431829983140141232145135283659881487190625688517345280,1431833731240557807378831425378253756606408329447285295,[126943,26161,24571,16381,6007,73],0,false⟩

private abbrev t120 : OneCache.State := ⟨1478390625395013482950963983330192732929872150281584640,1478394862162003043657002069871935420875184501303617615,[131071,26161,24571,16381,6007,3967,73],0,false⟩

private abbrev t121 : OneCache.State := ⟨11279225352439983237846099726335088599623658373120,11279343730970260726301028220368620220149266438065,[26161,24571,16381,6007,3967,73],0,false⟩

private abbrev t122 : OneCache.State := ⟨431130087624798686562422587200332107622645760,431151092502972391204503964694339674330081665,[24571,16381,6007,3967,127,103,73],0,false⟩

private abbrev t123 : OneCache.State := ⟨17545583901383635298812574768042166190080,17547152842903113068434494513627433736115,[16381,6143,6007,3967,127,103,73],0,false⟩

private abbrev t124 : OneCache.State := ⟨1071028195664975906410241409354301440,1071189356138398941971460503853698415,[8191,6143,6007,3967,127,103,73],0,false⟩

private abbrev t125 : OneCache.State := ⟨130740746541134754200468922040320,130776383364473073125559822226065,[6143,6007,3967,127,103,73],0,false⟩

private abbrev t126 : OneCache.State := ⟨44658982256752264360217474643982181697075208519680,44659004291764472278096372590291823690228518838035,[262111,13183,9343,7933,6007,127],1,false⟩

private abbrev t127 : OneCache.State := ⟨53907279003549484287090736927568407518545581178880,53907340885638729959975695107092111316103068179835,[316391,9343,8191,7933,6007,127],0,false⟩

private abbrev t128 : OneCache.State := ⟨51513457495786149668993928936254836787737824947381207040,51513491862291438741384535270138479508462908569088019245,[576671,524287,13183,9343,8191,7933,127],0,false⟩

private abbrev t129 : OneCache.State := ⟨68030008042961798788767910479658668259884162694785269760,68030082069481045740049345939146500212116738816820432365,[761567,524287,13183,9343,8191,6007,127],0,false⟩

private abbrev t130 : OneCache.State := ⟨69702244469077713419274622006638806960335115893509980160,69702322511018934299104194371366938445352718514799570765,[780287,524287,13183,9343,8191,7933,6007],0,false⟩

private abbrev t131 : OneCache.State := ⟨70251081039700372580056311943698955046636967199758090240,70251160399523677210793990779890569455235296466956826445,[786431,524287,13183,9343,8191,7933,6007,127],0,false⟩

private abbrev t132 : OneCache.State := ⟨89328868916448431116811513193383477588191944376320,89329083415485499949511134199809734681409171900595,[524287,13183,9343,8191,7933,6007,127],1,false⟩

private abbrev t133 : OneCache.State := ⟨170381295998474943383811022173659281898864640,170382030100852204898292603478266168494372685,[13183,9343,8191,7933,6007,127],1,false⟩

private abbrev t134 : OneCache.State := ⟨13435971869038824073483207916820033654539503534080,13436017006023877097552900461509481381159472025585,[63463,16381,9343,6007,127,103],1,false⟩

private abbrev t135 : OneCache.State := ⟨16747118346282099135081552991493318136403203194880,16747226781392413690618582248030892105539569759385,[79103,16381,9343,7933,6007,127],0,false⟩

private abbrev t136 : OneCache.State := ⟨27749270528467426398581731817619996394299158691840,27749589288192420702667006230252418481791802433945,[131071,16381,9343,7933,6007,127,103],1,false⟩

private abbrev t137 : OneCache.State := ⟨211710132816066180409101347485504122881310720,211714180010775996999084513204693780331208295,[16381,9343,7933,6007,127,103],1,false⟩

private abbrev t138 : OneCache.State := ⟨1122683764161240555347728619324219740351276381278044160,1122691698385072787571008451579579122676582011756816085,[63463,52321,9343,8191,6007],1,false⟩

private abbrev t139 : OneCache.State := ⟨17690088304570158756897274349618992505219910205440,17690492072310996763011651695942188719042308301795,[52321,9343,8191,7933,6007],1,false⟩

private abbrev t140 : OneCache.State := ⟨338100384246973715777249997125855137518059520,338114563412606730815765212743299797768435395,[26161,9343,8191,7933,6007],1,false⟩

private abbrev t141 : OneCache.State := ⟨12923338592117334904718675832346729512960,12924374580964287711317044942597752294195,[9343,8191,7933,6007,127,103],1,false⟩

private abbrev t142 : OneCache.State := ⟨1383062777409817519768693903290531840,1383321693349490282705452739226988365,[8191,7933,6007,127,103,73],1,false⟩

private abbrev t143 : OneCache.State := ⟨168830905445534365206139392491520,168883127011291696093938803470515,[7933,6007,127,103,73],1,false⟩

private abbrev t144 : OneCache.State := ⟨21279418382346151399815905280,21288683601574649703005017455,[6007,3967,127,103,73],1,false⟩

private abbrev t145 : OneCache.State := ⟨174238129596309928786640299639640916775403520,174239522375484450589347671577657578335430565,[13183,9343,8191,7933,6143,751,127],0,false⟩

private abbrev t146 : OneCache.State := ⟨216502505995657558660705505817399688911912960,216507442617978516658128211189684350353689455,[16381,9343,7933,6143,751,127,103],0,false⟩

private abbrev t147 : OneCache.State := ⟨324740543115938074191848107004342885846876160,324754555434121856590371056537557790888254905,[24571,9343,8191,7933,751,127,103],0,false⟩

private abbrev t148 : OneCache.State := ⟨82719036008390134655461152423116652854487990173339634046068656323952640,82719057642221139523474209210657268787939826868253547944769411785023635,[1048447,524287,131071,63463,52321,9343,6143,751],0,false⟩

private abbrev t149 : OneCache.State := ⟨78896651057935285923060707276962379492819853891980941397254471680,78896746943070216733391586995486914253118972030301529733758036205,[524287,131071,63463,52321,9343,8191,6143,751],0,false⟩

private abbrev t150 : OneCache.State := ⟨150483419528837749334451117090153464303626735481225855631360,150483889440459551225553155038150696570998273903990619133715,[131071,63463,52321,9343,8191,6143,751],0,false⟩

private abbrev t151 : OneCache.State := ⟨1148097377997114176440819679948070253781331905221754880,1148109722520309994015099869827427093491300698888317165,[63463,52321,9343,8191,6143,751],0,false⟩

private abbrev t152 : OneCache.State := ⟨18090529717589722936480834488025813906802784337920,18091009289197012338135604522752266572511553170955,[52321,9343,8191,7933,6143,751],0,false⟩

private abbrev t153 : OneCache.State := ⟨345753788417677514935989344597412444226191360,345769562684142358481978641898133953336357355,[26161,9343,8191,7933,6143,751],0,false⟩

private abbrev t154 : OneCache.State := ⟨13215877548263799210151721756647520993280,13216985691836793642520493937469284558555,[9343,8191,7933,6143,751,127,103],0,false⟩

private abbrev t155 : OneCache.State := ⟨5664138561858393049681377443194810661313466859520,5664138801120019775940832293977782359906234591555,[18541,16381,13183,7933,6143,751],0,false⟩

private abbrev t156 : OneCache.State := ⟨187672819550144591579727171899867986289049690245345480540160,187672895738388124950819637759048700343770376066775432395915,[190753,131071,24571,16381,13183,7933,73],0,false⟩

private abbrev t157 : OneCache.State := ⟨1445988804856615719668228453788327462279115061279917417101315313553747797912668078080,1445989140361980643955028862618977256403130083820569641198635337317060544337745647265,[3348481,1048573,1015423,786271,131071,16381,751,73],0,false⟩

private abbrev t158 : OneCache.State := ⟨90519139531768415741326877224800822169519862218516132243266995304956249006081754896994346771415040,90519140129387537029807975583518773044098573370877759734181193177065933876299414676080889902263095,[8123383,6152191,4194271,1048573,786271,16381,13183,127,73],0,false⟩

private abbrev t159 : OneCache.State := ⟨11143033436775660948851719581987115489003088148795641353808584612638802869109936806753730560,11143034882066687860194204259914714478450489576925987576134375687698823738373460253699830465,[6152191,4194271,1048573,1015423,786271,16381,13183,127,73],0,false⟩

private abbrev t160 : OneCache.State := ⟨1811229792044146370732857424148517388437013693460093793205508640276311738825761095680,1811230321371148564827425588691039416437248059581698223630309216293646237311790263615,[4194271,1048573,1015423,786271,16381,13183,751,127,73],0,false⟩

private abbrev t161 : OneCache.State := ⟨431834128078519078098143712221934435448395739108024895191706365318298798653440,431834357238993037127888395549796237877153874792949292887920026219966768316065,[1048573,1015423,786271,131071,16381,13183,751,127,73],0,false⟩

private abbrev t162 : OneCache.State := ⟨411829902399371983377562014909710173481695845126834057674237932008898560,411830513697179917018546534718895334780843941998267448129906097353228405,[1015423,786271,524287,131071,16381,13183,751,127,73],0,false⟩

private abbrev t163 : OneCache.State := ⟨405574324025601111828715900854923828353176451538307207308708413440,405575325452722576717827481472150359781927277595905793083184148235,[786271,524287,131071,16381,13183,7933,751,127,73],0,false⟩

private abbrev t164 : OneCache.State := ⟨515819365341257366189710304900751684344827809636241920491520,515821295014979029771958372459559566335178682153997531491285,[524287,131071,24571,16381,13183,7933,751,127,73],0,false⟩

private abbrev t165 : OneCache.State := ⟨983847361261858684901638612557891243638663882515415040,983852918372912221306189877795099947805645919418176555,[131071,24571,16381,13183,7933,751,127,73],0,false⟩

private abbrev t166 : OneCache.State := ⟨7506159677595967749798878574813013028249083576320,7506259343202632323749646205454295365150536117205,[24571,16381,13183,7933,751,127,73],0,false⟩

private abbrev t167 : OneCache.State := ⟨305476138596612719754146124646468054218178560,305492627211046857016387049996104975994079855,[16381,13183,7933,6143,751,127,73],0,false⟩

private abbrev t168 : OneCache.State := ⟨18647060102344812584186675903214995374080,18649205006473771870849584884689883156955,[13183,8191,7933,6143,751,127,73],0,false⟩

private abbrev t169 : OneCache.State := ⟨1414370456791930566154935975668613120,1414640446520046413627367434172030885,[8191,7933,6143,751,127,103,73],0,false⟩

private abbrev t170 : OneCache.State := ⟨172652643651358711688834957967360,172706683740696668737317474566235,[7933,6143,751,127,103,73],0,false⟩

private abbrev t171 : OneCache.State := ⟨21761109610708181458133975040,21770664785162822228326922295,[6143,3967,751,127,103,73],0,false⟩

private abbrev t172 : OneCache.State := ⟨3541847267367868075868160,3543979291089503862661065,[3967,751,127,103,73],1,false⟩

private abbrev t173 : OneCache.State := ⟨892602637945531269120,893365084721326912695,[751,127,103,73,31],1,false⟩

private abbrev t174 : OneCache.State := ⟨904472353875658014720,905260758286191452145,[761,103,73,47,31],0,false⟩

private abbrev t175 : OneCache.State := ⟨1455360113851956430110720,1455793720435478824344945,[1487,823,127,73,47],0,false⟩

private abbrev t176 : OneCache.State := ⟨5914583502694350931969966080,5914948626965413764409315635,[3967,1523,823,73,47],0,false⟩

private abbrev t177 : OneCache.State := ⟨8687044519582327931330887680,8688279720022048400608288935,[5827,1523,823,73],0,false⟩

private abbrev t178 : OneCache.State := ⟨4722739471766517956943679764478033920,4722795138034078754739569205307115535,[63487,8191,6091,823,73,47],0,false⟩

private abbrev t179 : OneCache.State := ⟨1171561144667914868997034680031280722083840,1171574718557706600392537320063643830046835,[131071,120157,8191,6091,47,31],0,false⟩

private abbrev t180 : OneCache.State := ⟨8938302190154379798866536560297246720,8938473945859164883097995132894719885,[120157,8191,6091,47,31],0,false⟩

private abbrev t181 : OneCache.State := ⟨225539579082309627260357140322181914369804206080,225541102956851801749618524876622150076859846195,[154723,149503,131071,8191,6091,31],0,false⟩

private abbrev t182 : OneCache.State := ⟨284121212210718014455228218857301525901910999040,284123510521531650309390952232229855248610933615,[194911,149503,131071,8191,823,47,31],0,false⟩

private abbrev t183 : OneCache.State := ⟨1457689686682800517439809857049855965265920,1457708957019006881650553084393542977300465,[149503,131071,8191,6091,823,47,31],0,false⟩

private abbrev t184 : OneCache.State := ⟨1508585583544986269667414519492334080491520,1508605867152176222213724974593300134959565,[154723,131071,8191,6091,73,31],0,false⟩

private abbrev t185 : OneCache.State := ⟨9750171812679262878851467900857876480,9750365925894509686431396589991792655,[131071,8191,6091,823,73,47,31],0,false⟩

private abbrev t186 : OneCache.State := ⟨74387907506403067618190520483840,74389956023029576995913639096305,[8191,6091,823,73,47,31],0,false⟩

private abbrev t187 : OneCache.State := ⟨9080555115527718215111147520,9081913810649441703810723855,[6091,823,73,47,31],0,false⟩

private abbrev t188 : OneCache.State := ⟨1490570439187084408258560,1491038222073459481827405,[1523,823,73,47,31],0,false⟩

private abbrev t189 : OneCache.State := ⟨978064592642443837440,979013934388351596735,[823,127,73,47,31],1,false⟩

private abbrev t190 : OneCache.State := ⟨1186971593012674560,1189567356486453945,[127,103,73,47,31],1,false⟩

private abbrev t191 : OneCache.State := ⟨9273215570411520,9366672098318535,[103,73,47,31],1,false⟩

private abbrev t192 : OneCache.State := ⟨89165534330880,90938564061345,[73,47,31,13],1,false⟩

private abbrev t193 : OneCache.State := ⟨1204939653120,1245733754265,[47,37,31,13],1,false⟩

private abbrev t194 : OneCache.State := ⟨862409048048271360,863128869315267555,[103,73,71,61],0,false⟩

private abbrev t195 : OneCache.State := ⟨8292394692771840,8379891935099685,[73,71,61,13],0,false⟩

private abbrev t196 : OneCache.State := ⟨112059387740160,114793040206845,[71,61,37,13],0,false⟩

private abbrev t197 : OneCache.State := ⟨110531736498352030216654726103040,110531785296220402694584624184565,[74167,8191,617,191,61],0,false⟩

private abbrev t198 : OneCache.State := ⟨43576923013631361971188304529409966080,43577001997208198797790144000289436515,[223087,131071,8191,617,127,61],0,false⟩

private abbrev t199 : OneCache.State := ⟨51199681044919240609051624815376465920,51199808014318352011043101722914667795,[262111,131071,617,191,127,73,61],0,false⟩

private abbrev t200 : OneCache.State := ⟨37884119751088286362671221290288563659735040,37884184810296599997378431958433691372677245,[499711,388111,131071,8191,617,73],0,false⟩

private abbrev t201 : OneCache.State := ⟨22655309757066812657459193071133205685540109680640,22655311041336446659090300515193381482981498888195,[569983,524287,388111,131071,8191,617],0,false⟩

private abbrev t202 : OneCache.State := ⟨30852707883466756004726956833983338450976369541120,30852724014255193509570868177127952532095487143465,[776221,524287,131071,8191,617,73,61],0,false⟩

private abbrev t203 : OneCache.State := ⟨87383756872568204397701997051422678853116900079587819520,87383790116585728012011236627144830745875712806469620215,[2096893,524287,388111,131071,617,73,61],0,false⟩

private abbrev t204 : OneCache.State := ⟨41672949072565520430552043666214257303000008622080,41672984800171362111472181283043450832195878762755,[1048447,524287,388111,131071,617,73,61],0,false⟩

private abbrev t205 : OneCache.State := ⟨39747273181469677495261609222597837282344960,39747345168779501597574489967583912999127165,[524287,388111,131071,8191,617,73,61],0,false⟩

private abbrev t206 : OneCache.State := ⟨75811907160701136580012529797740625920,75812189065873274747560954148365137795,[388111,131071,8191,617,73,61],0,false⟩

private abbrev t207 : OneCache.State := ⟨195335127903030920404451626844160,195336357552023196321570257344845,[131071,8191,617,191,127,73,61],0,false⟩

private abbrev t208 : OneCache.State := ⟨222804130264394643586327636869120,222805742407551051870083528651085,[149503,8191,617,191,127,61],0,false⟩

private abbrev t209 : OneCache.State := ⟨52513596678536231125435906044230369280,52513760041969865250968948394303215715,[223087,157951,8191,127,61],0,false⟩

private abbrev t210 : OneCache.State := ⟨61699615634209319249579790060717342720,61699848751208108723487796386966565395,[262111,157951,191,127,73,61],0,false⟩

private abbrev t211 : OneCache.State := ⟨235394089680019683378020808130560,235395877133001318996485444666445,[157951,8191,191,127,73,61],0,false⟩

private abbrev t212 : OneCache.State := ⟨1490288756584403384433377280,1490309508220912301894166195,[8191,617,191,127,73,61],0,false⟩

private abbrev t213 : OneCache.State := ⟨181920014231494553763840,181944757443646966413645,[617,191,127,73,61],0,false⟩

private abbrev t214 : OneCache.State := ⟨224309143761163187650560,224408363718987587424285,[761,191,103,73,61],0,false⟩

private abbrev t215 : OneCache.State := ⟨17363354302964883832033278689280,17363378804034667570866643298355,[36671,1951,823,127,73],0,false⟩

private abbrev t216 : OneCache.State := ⟨18704241611701700777177209896960,18704304570253919256413651392515,[39503,1951,191,127,73],0,false⟩

private abbrev t217 : OneCache.State := ⟨23090533994518746038410747576320,23090722754666047651508101598835,[48767,1951,823,191,73],0,false⟩

private abbrev t218 : OneCache.State := ⟨35116853783330592933416345272320,35117387465813290876400052725835,[74167,1951,823,191],1,false⟩

private abbrev t219 : OneCache.State := ⟨473477157039836491929354240,473490736659340284444565005,[1951,823,191,127,73],1,false⟩

private abbrev t220 : OneCache.State := ⟨710215735559754737894031360,710357450641665306288693885,[2927,823,191,127,73],0,false⟩

private abbrev t221 : OneCache.State := ⟨242560018975326071685120,242691305309759243692755,[823,191,127,73,61],1,false⟩

private abbrev t222 : OneCache.State := ⟨294368955067143290880,294886154689865423685,[191,127,103,73,61],1,false⟩

private abbrev t223 : OneCache.State := ⟨177553933889938684473507840,177678105252075789646279995,[617,487,383,127,73],0,false⟩

private abbrev t224 : OneCache.State := ⟨218925724310895271146946560,219145928844132375884633835,[761,487,383,103,73],0,false⟩

private abbrev t225 : OneCache.State := ⟨360789593664355406850167930880,360951199008110380778844550815,[1523,823,487,383,73],0,false⟩

private abbrev t226 : OneCache.State := ⟨9097518153889219978267565548225167360,9097541213267541333070724763319313805,[8191,3061,823,487,127,73],1,false⟩

private abbrev t227 : OneCache.State := ⟨1110536884019680173128364935086080,1110675279363635860465233153866355,[3061,823,487,127,73],1,false⟩

private abbrev t228 : OneCache.State := ⟨137088700572386683002315764271442726748160,137091389461546226441647004601845516635455,[9343,8191,4937,1531,487,127],0,false⟩

private abbrev t229 : OneCache.State := ⟨228637661571069570623725264384221260021760,228651944983332424985570509762448751549855,[15583,8191,4937,1531,127,73],0,false⟩

private abbrev t230 : OneCache.State := ⟨14671307852353026862405368607817072640,14673165949004198484603125827019749185,[8191,4937,1531,487,127,73],0,false⟩

private abbrev t231 : OneCache.State := ⟨1790931134320437849414717847633920,1791376626663923633817986305337535,[4937,1531,487,127,73],0,false⟩

private abbrev t232 : OneCache.State := ⟨17363127397559961317111578400988856320,17365871711572114998083059389766334715,[8191,5843,1531,823,127,73],0,false⟩

private abbrev t233 : OneCache.State := ⟨2119522387397456215467721972776960,2120116189912356854850819117295365,[5843,1531,823,127,73],0,false⟩

private abbrev t234 : OneCache.State := ⟨170569659035387561840062384707117074350080,170579786401109675720283076619229695906745,[9343,8191,6143,1531,823,487,127],0,false⟩

private abbrev t235 : OneCache.State := ⟨4660310065591538258688768038748150894333788160,4660501996895321493013825660711344588556979445,[16381,15583,6143,1531,823,127,73],0,false⟩

private abbrev t236 : OneCache.State := ⟨284477479281622406219556100521801421946880,284506562291393778952067984903934105888345,[15583,8191,6143,1531,823,127,73],0,false⟩

private abbrev t237 : OneCache.State := ⟨18254458372794045573636813431840440320,18257496136263478082016812225112886215,[8191,6143,1531,823,487,127,73],0,false⟩

private abbrev t238 : OneCache.State := ⟨2228327438085210641313087577128960,2228970349928394345259041902711865,[6143,1531,823,487,127,73],0,false⟩

private abbrev t239 : OneCache.State := ⟨362683502292514752817885347840,362847200053458301360742618055,[1531,823,487,127,73],1,false⟩

private abbrev t240 : OneCache.State := ⟨236738578519918245964677120,237000130668490072737258405,[823,487,383,127,73],1,false⟩

private abbrev t241 : OneCache.State := ⟨5863632399684137510357754300649201259635707740160,5864370867827047581456434441373500593657048164765,[9343,8191,6121,6091,487,103],0,false⟩

private abbrev t242 : OneCache.State := ⟨154567897710418719030129413320848820023282086808914526826659840,154568057678099077394854664840058917150927599114985413669608165,[97927,15583,13183,8191,6091,73],0,false⟩

private abbrev t243 : OneCache.State := ⟨206881826328527105023253027354692187506041476209235814682460160,206882574651792908730186728637161991380203941135746557691844045,[131071,15583,13183,12241,8191,6091,73],0,false⟩

private abbrev t244 : OneCache.State := ⟨1578383074405876960931801050984895229385692414926420705280,1578400825901937947602343223422129924851446476609979001395,[15583,13183,12241,8191,6091,73],0,false⟩

private abbrev t245 : OneCache.State := ⟨101282281468549599649114543826032804760375539972177920,101289920163122501931742490112438550012927323147659565,[13183,12241,8191,6091,487,73],0,false⟩

private abbrev t246 : OneCache.State := ⟨192060929937202628576424457601801074758905275038200681012920320,192063972754679586346439677216491323814711750064672385748452655,[97927,16381,15583,6091,103,73],0,false⟩

private abbrev t247 : OneCache.State := ⟨1961246323188491836618990049850921848285528909384452669440,1961297423128244369238715341187734984373173384916033226265,[16381,15583,12241,6091,103,73],0,false⟩

private abbrev t248 : OneCache.State := ⟨119719589988309842303686366124461106597822543607889920,119730017894404759736201412684679505791659445999391565,[15583,12241,8191,6091,103,73],0,false⟩

private abbrev t249 : OneCache.State := ⟨7682211883233434439404925957678459098936251514880,7683374054700940751857884405100398241138384521555,[12241,8191,6091,487,103,73],0,false⟩

private abbrev t250 : OneCache.State := ⟨627529152363456497255752814709888833437040640,627675357789473143685800539588301465659536355,[8191,6121,6091,487,103,73],0,false⟩

private abbrev t251 : OneCache.State := ⟨76602679731867248200165138514390726737920,76629881307468336428494755168880657509405,[6121,6091,487,103,73],0,false⟩

private abbrev t252 : OneCache.State := ⟨12512688620037119928155037326754447360,12519176818733595234192902331135542805,[6091,3061,487,103,73],0,false⟩

private abbrev t253 : OneCache.State := ⟨2053954139861641485251975923630080,2055356561932949472039550538685855,[3061,1523,487,103,73],0,false⟩

private abbrev t254 : OneCache.State := ⟨670788419288583110794244259840,671465717717396103247157967555,[1531,1523,487,103,73],0,false⟩

private abbrev t255 : OneCache.State := ⟨437851448621790542293893120,438579828685431811395922905,[1523,487,383,103,73],0,false⟩

private abbrev t256 : OneCache.State := ⟨287304100145531851898880,287970997167059626655235,[487,383,127,103,73],1,false⟩

private abbrev t257 : OneCache.State := ⟨588737910134286581760,591316215948787734405,[383,127,103,73,61],1,false⟩

private abbrev t258 : OneCache.State := ⟨1533171640974704640,1543906569056887035,[127,103,73,61],2,false⟩

private abbrev t259 : OneCache.State := ⟨11977903445114880,12156744638243205,[103,73,61],2,false⟩

private abbrev t260 : OneCache.State := ⟨115172148510720,118026646973235,[73,61,13],2,false⟩

private abbrev t261 : OneCache.State := ⟨1556380385280,1616803383195,[61,37,13],2,false⟩

private abbrev t262 : OneCache.State := ⟨25102909440,26504973495,[37,31,13],2,false⟩

private abbrev t263 : OneCache.State := ⟨660602880,716350635,[31,19,13],2,false⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p0 : Checked t0 312 :=
  ⟨blockTape _ _ 28 0x424909425990909090999090940902666599941906425166459926640240999990940990025999991024999124259999909402664090264999991264192401966416400999666499999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p1 : Checked t1 6344 :=
  ⟨blockTape _ _ 34 0x42502426424426666590909006666451999644264026419019966664250009999642409940990911409999990642599999906440999640991966425126426640990991066650959999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p2 : Checked t2 7592 :=
  ⟨blockTape _ _ 43 0x1026424066665064026664099409900999964240666410999999026502640266659090199926441640994099090665909424265499090990909995065999999025909094400259999966450196419642566666599900996409909026666424099940904250642409066505916642566666659990642599640199909666590240999942599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p3 : Checked t3 131072 :=
  ⟨blockTape _ _ 41 0x424019990644099909110944166666640990264409424265966659999990026664091964242642425091009959999914666409942419090266502590942419999094246642466659064066644199066659996664241002666659966644241110599999964099092424259994194250906659999026506509666409942424099406590659906466665999096419199 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p4 : Checked t4 131072 :=
  ⟨blockTape _ _ 20 0x40990902664099009999990264026402666664090666424664246499990900266664099006599919910906664999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p5 : Checked t4 131071 :=
  ⟨blockSplit (L:=131071) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p3.exclusion) p4.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p6 : Checked t4 30368 :=
  ⟨blockJump (M:=131071) (by decide +kernel) p5.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p7 : Checked t5 131072 :=
  ⟨blockTape _ _ 40 0x10924244092666426419026409924244266466664166642424240666666651064964256424264419990259019666424096664199425026590940991409909025999641910906659966664194564026424266566642599902640999090666406664265990941906641990649424942466419246424246656666641964446590959911659902565911902651664599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p8 : Checked t6 131072 :=
  ⟨blockTape _ _ 31 0x1094240926664092651090664266424914249644419999090966666640994090242659990919999112402664664099994249109099259091066646640666644242649909909144250941919999991164099091199966666409924426499099096640991999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p9 : Checked t6 131071 :=
  ⟨blockSplit (L:=131071) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p7.exclusion) p8.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p10 : Checked t6 31232 :=
  ⟨blockJump (M:=131071) (by decide +kernel) p9.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p11 : Checked t7 39104 :=
  ⟨blockTape _ _ 40 0x102642424264099999090264242666424199064066640992666642426409901999090266664009999009999090642599059064194424199910664416644066519999999664040999664166666401999019026441990441666466666664091094099090650591096599999996424009666659106659900096665090990646651999999459 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p12 : Checked t8 39104 :=
  ⟨blockTape _ _ 40 0x4092642426424026664026666642642424009999999409902664090266641902642419999990924240999090999902642426424099999906409266409264109906666402642664249064196406565999990099199090196409650199091026666424099996640265659990250264265964425966666409909402664419166666640266419402664424666664099409009659990642599900599909666659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p13 : Checked t8 39103 :=
  ⟨blockSplit (L:=39103) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p11.exclusion) p12.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p14 : Checked t8 31232 :=
  ⟨blockJump (M:=39103) (by decide +kernel) p13.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p15 : Checked t8 31231 :=
  ⟨blockSplit (L:=31231) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p10.exclusion) p14.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p16 : Checked t8 30368 :=
  ⟨blockJump (M:=31231) (by decide +kernel) p15.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p17 : Checked t8 30367 :=
  ⟨blockSplit (L:=30367) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p6.exclusion) p16.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p18 : Checked t8 8192 :=
  ⟨blockJump (M:=30367) (by decide +kernel) p17.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p19 : Checked t9 8192 :=
  ⟨blockTape _ _ 21 0x102640999424265909025909401996666590942426590940909965990249940995102665109966640665999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p20 : Checked t9 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p18.exclusion) p19.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p21 : Checked t9 7592 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p20.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p22 : Checked t9 7591 :=
  ⟨blockSplit (L:=7591) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p2.exclusion) p21.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p23 : Checked t9 6344 :=
  ⟨blockJump (M:=7591) (by decide +kernel) p22.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p24 : Checked t9 6343 :=
  ⟨blockSplit (L:=6343) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p1.exclusion) p23.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p25 : Checked t9 1532 :=
  ⟨blockJump (M:=6343) (by decide +kernel) p24.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p26 : Checked t10 11468 :=
  ⟨blockTape _ _ 34 0x425026409009999999009990241909266664091990990999911066419090096666419024266599994199909091026664190099901990646666664249406641910066640964599999902641994424264464095999199190909909950659999019902419096659906409590964096666642425026599110926466642506590646466640990642419990902599016590666664241990941659065990950966666664499 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p27 : Checked t11 11468 :=
  ⟨blockTape _ _ 34 0x102426590264246424999090266424664242642409999090264241999990264242664240666666650924066424249445909066424096665999902459666425064242641919991164199902591911999991099999009026666409026664190244099999904240666599164666659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p28 : Checked t11 11467 :=
  ⟨blockSplit (L:=11467) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p26.exclusion) p27.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p29 : Checked t11 8192 :=
  ⟨blockJump (M:=11467) (by decide +kernel) p28.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p30 : Checked t12 8192 :=
  ⟨blockTape _ _ 15 0x10924250902566599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p31 : Checked t12 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p29.exclusion) p30.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p32 : Checked t12 1664 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p31.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p33 : Checked t13 7592 :=
  ⟨blockTape _ _ 27 0x42424264190099009999990099009999902640266642426424066642409999902650241666424466666666659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p34 : Checked t14 98048 :=
  ⟨blockTape _ _ 32 0x42490909106666419909090941944099599999066642424666641924099264099909019664026590419996644259916425999026409266409926424919019664666425096499 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p35 : Checked t15 262112 :=
  ⟨blockTape _ _ 39 0x4246490264096425091009999666644244259964250659094099242490646659640996424249942426419199664242641919999991110664165999902659902651090665991041996664259090941966509419025999091419990959901999109099599999026501966446645910192656590659909066451919909440959966409664064425109964464496666642426509424249964249095990966664091094196425999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p36 : Checked t16 405782 :=
  ⟨blockTape _ _ 35 0x1009990026666406664099090266409906441066599999902642406599909025990196416505916666425101026596599919166664066424416599094642409599666409640656640641066665999906409640966645999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p37 : Checked t17 405782 :=
  ⟨blockTape _ _ 46 0x42492402664264026642664026664099266409924902640990264241999990902666409910664096419424502659910964099502590940990996659065911650259199999094424199666666642441066410264099090999965902642426642426419066665999999902642409664404099996646666424242509666406599999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p38 : Checked t17 405781 :=
  ⟨blockSplit (L:=405781) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p36.exclusion) p37.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p39 : Checked t17 262112 :=
  ⟨blockJump (M:=405781) (by decide +kernel) p38.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p40 : Checked t17 262111 :=
  ⟨blockSplit (L:=262111) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p35.exclusion) p39.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p41 : Checked t17 131072 :=
  ⟨blockJump (M:=262111) (by decide +kernel) p40.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p42 : Checked t18 131072 :=
  ⟨blockTape _ _ 18 0x10902664092664099024999024990909249999090264990924099026641999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p43 : Checked t18 131071 :=
  ⟨blockSplit (L:=131071) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p41.exclusion) p42.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p44 : Checked t18 98048 :=
  ⟨blockJump (M:=131071) (by decide +kernel) p43.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p45 : Checked t18 98047 :=
  ⟨blockSplit (L:=98047) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p34.exclusion) p44.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p46 : Checked t18 15608 :=
  ⟨blockJump (M:=98047) (by decide +kernel) p45.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p47 : Checked t19 15608 :=
  ⟨blockTape _ _ 27 0x1009965090964092642642490909909919966409264264249026419906665902642642440996664402665909099425094250965990256425666659999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p48 : Checked t19 15607 :=
  ⟨blockSplit (L:=15607) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p46.exclusion) p47.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p49 : Checked t19 9344 :=
  ⟨blockJump (M:=15607) (by decide +kernel) p48.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p50 : Checked t20 9344 :=
  ⟨blockTape _ _ 43 0x4242426642426409940990902599964240909966424099942491026641909424066642450646664599999110642419966666441964640664254240999101999091094259666640990664599126666659091199266666406564099599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p51 : Checked t20 9343 :=
  ⟨blockSplit (L:=9343) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p49.exclusion) p50.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p52 : Checked t20 8192 :=
  ⟨blockJump (M:=9343) (by decide +kernel) p51.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p53 : Checked t21 8192 :=
  ⟨blockTape _ _ 6 0x109099 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p54 : Checked t21 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p52.exclusion) p53.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p55 : Checked t21 7592 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p54.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p56 : Checked t21 7591 :=
  ⟨blockSplit (L:=7591) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p33.exclusion) p55.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p57 : Checked t21 6471 :=
  ⟨blockJump (M:=7591) (by decide +kernel) p56.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p58 : Checked t21 1952 :=
  ⟨blockJump (M:=6471) (by decide +kernel) p57.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p59 : Checked t22 1952 :=
  ⟨blockTape _ _ 9 0x424264265 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p60 : Checked t22 1951 :=
  ⟨blockSplit (L:=1951) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p58.exclusion) p59.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p61 : Checked t22 1664 :=
  ⟨blockJump (M:=1951) (by decide +kernel) p60.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p62 : Checked t22 1663 :=
  ⟨blockSplit (L:=1663) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p32.exclusion) p61.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p63 : Checked t22 1532 :=
  ⟨blockJump (M:=1663) (by decide +kernel) p62.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p64 : Checked t22 1531 :=
  ⟨blockSplit (L:=1531) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p25.exclusion) p63.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p65 : Checked t22 384 :=
  ⟨blockJump (M:=1531) (by decide +kernel) p64.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p66 : Checked t23 488 :=
  ⟨blockTape _ _ 42 0x109249424090999909965026426424026664242406666409902409999909009966419099424919066416599090926449094099090999659090990909990909990265909242492642466466664242659999999026424096665909190199100919992664599019999094259009990099909019990909066590940965909991095999909024099966509142566425990949999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p67 : Checked t24 488 :=
  ⟨blockTape _ _ 51 0x425090964242426424099996659091090996640964099064099026424059094099042402642406666599666599666666502426409909642509099090266664190499966409942419906411999990199016451999964024966442542419906419991664192666519999666659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p68 : Checked t24 487 :=
  ⟨blockSplit (L:=487) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p66.exclusion) p67.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p69 : Checked t24 384 :=
  ⟨blockJump (M:=487) (by decide +kernel) p68.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p70 : Checked t24 383 :=
  ⟨blockSplit (L:=383) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p65.exclusion) p69.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p71 : Checked t24 312 :=
  ⟨blockJump (M:=383) (by decide +kernel) p70.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p72 : Checked t24 311 :=
  ⟨blockSplit (L:=311) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p0.exclusion) p71.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p73 : Checked t24 74 :=
  ⟨blockJump (M:=311) (by decide +kernel) p72.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p74 : Checked t25 488 :=
  ⟨blockTape _ _ 14 0x40266425909099066590099659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p75 : Checked t26 7622 :=
  ⟨blockTape _ _ 32 0x4096424066640199096666406444264666442409942409665094240266599999026599091019419999966599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p76 : Checked t27 78692 :=
  ⟨blockTape _ _ 22 0x4009999024242666644250966449909990099910591025664242656666499 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p77 : Checked t28 78692 :=
  ⟨blockTape _ _ 33 0x40991026409999909026424266642426424066640990666666424264190066664190406659999900666400999990240666450026659909409965999090266591999002666406409902640964599999910265064409911999964249664250900996659640996641066644101999666425999910906664194066499906441901906599964164419096664240099966599999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p78 : Checked t28 78691 :=
  ⟨blockSplit (L:=78691) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p76.exclusion) p77.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p79 : Checked t28 8192 :=
  ⟨blockJump (M:=78691) (by decide +kernel) p78.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p80 : Checked t29 8192 :=
  ⟨blockTape _ _ 10 0x10256442599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p81 : Checked t29 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p79.exclusion) p80.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p82 : Checked t29 7622 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p81.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p83 : Checked t29 7621 :=
  ⟨blockSplit (L:=7621) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p75.exclusion) p82.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p84 : Checked t29 6008 :=
  ⟨blockJump (M:=7621) (by decide +kernel) p83.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p85 : Checked t30 6008 :=
  ⟨blockTape _ _ 16 0x109090256641642566642419909599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p86 : Checked t30 6007 :=
  ⟨blockSplit (L:=6007) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p84.exclusion) p85.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p87 : Checked t30 1952 :=
  ⟨blockJump (M:=6007) (by decide +kernel) p86.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p88 : Checked t31 1952 :=
  ⟨blockTape _ _ 11 0x409909099909026665 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p89 : Checked t31 1951 :=
  ⟨blockSplit (L:=1951) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p87.exclusion) p88.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p90 : Checked t31 752 :=
  ⟨blockJump (M:=1951) (by decide +kernel) p89.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p91 : Checked t32 752 :=
  ⟨blockTape _ _ 13 0x110940266599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p92 : Checked t32 751 :=
  ⟨blockSplit (L:=751) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p90.exclusion) p91.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p93 : Checked t32 488 :=
  ⟨blockJump (M:=751) (by decide +kernel) p92.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p94 : Checked t32 487 :=
  ⟨blockSplit (L:=487) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p74.exclusion) p93.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p95 : Checked t32 192 :=
  ⟨blockJump (M:=487) (by decide +kernel) p94.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p96 : Checked t33 282 :=
  ⟨blockTape _ _ 14 0x1019900995909599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p97 : Checked t34 824 :=
  ⟨blockTape _ _ 44 0x4190264240242666664026640099994090926642500999026640990901966642409666666664026650240666642506419641966664026590911416666641916666409909240990999026424096664241666424424024415999966599109109101926665999064190902656659991199999419106419091665999199999090909990009966664264194266499 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p98 : Checked t35 6008 :=
  ⟨blockTape _ _ 40 0x1026425094099025902440999994099466666642495909425090266640990644664065909645999459999905645990099941909902665090264099064999901999064096665902641909040659999990944241992405964251096425026499999109466664109966664259909252442649250966425101966466642424664942590026424250666665919141096599919919966449999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p99 : Checked t36 7622 :=
  ⟨blockTape _ _ 24 0x416464002666641910640059966666659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p100 : Checked t37 131072 :=
  ⟨blockTape _ _ 24 0x40994242499064642426542599964245024656664242641910250666666599064099026640990264240966664099025905966664244026599906419590946666599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p101 : Checked t38 131072 :=
  ⟨blockTape _ _ 30 0x1102642424099999909006666424240999909066424096644240999641919999902640664266416459094999999026419090666424926642424990099640099659909090264099990940959019959996666424419199924066590265999006664416641642599064509990259641999906449906466641999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p102 : Checked t38 131071 :=
  ⟨blockSplit (L:=131071) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p100.exclusion) p101.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p103 : Checked t38 36038 :=
  ⟨blockJump (M:=131071) (by decide +kernel) p102.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p104 : Checked t39 36038 :=
  ⟨blockTape _ _ 19 0x4240266499002666642424099026664026666442509026666665 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p105 : Checked t39 36037 :=
  ⟨blockSplit (L:=36037) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p103.exclusion) p104.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p106 : Checked t39 12242 :=
  ⟨blockJump (M:=36037) (by decide +kernel) p105.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p107 : Checked t40 12242 :=
  ⟨blockTape _ _ 44 0x4250940990259024099994241940990664009996409911025666650909099959990265025646645059166646664194242641996666666590925642510902666424244199902640990910199666666510599142409964244199912640196642500999659999105964519990256664409641916400665990944106666596666409599999095999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p108 : Checked t40 12241 :=
  ⟨blockSplit (L:=12241) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p106.exclusion) p107.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p109 : Checked t40 8192 :=
  ⟨blockJump (M:=12241) (by decide +kernel) p108.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p110 : Checked t41 8192 :=
  ⟨blockTape _ _ 32 0x10264241599024099991009964190640996666640902665909506409906402665666402656419094026642409999659902590409996509099064996641099999999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p111 : Checked t41 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p109.exclusion) p110.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p112 : Checked t41 7622 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p111.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p113 : Checked t41 7621 :=
  ⟨blockSplit (L:=7621) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p99.exclusion) p112.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p114 : Checked t41 6122 :=
  ⟨blockJump (M:=7621) (by decide +kernel) p113.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p115 : Checked t42 6122 :=
  ⟨blockTape _ _ 19 0x102424266642424009996640964024266659999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p116 : Checked t42 6121 :=
  ⟨blockSplit (L:=6121) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p114.exclusion) p115.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p117 : Checked t42 6008 :=
  ⟨blockJump (M:=6121) (by decide +kernel) p116.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p118 : Checked t42 6007 :=
  ⟨blockSplit (L:=6007) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p98.exclusion) p117.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p119 : Checked t42 3062 :=
  ⟨blockJump (M:=6007) (by decide +kernel) p118.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p120 : Checked t43 3062 :=
  ⟨blockTape _ _ 14 0x4242640990240999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p121 : Checked t43 3061 :=
  ⟨blockSplit (L:=3061) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p119.exclusion) p120.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p122 : Checked t43 1532 :=
  ⟨blockJump (M:=3061) (by decide +kernel) p121.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p123 : Checked t44 1532 :=
  ⟨blockTape _ _ 2 0x4 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p124 : Checked t44 1531 :=
  ⟨blockSplit (L:=1531) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p122.exclusion) p123.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p125 : Checked t44 824 :=
  ⟨blockJump (M:=1531) (by decide +kernel) p124.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p126 : Checked t44 823 :=
  ⟨blockSplit (L:=823) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p97.exclusion) p125.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p127 : Checked t44 752 :=
  ⟨blockJump (M:=823) (by decide +kernel) p126.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p128 : Checked t45 60902 :=
  ⟨blockTape _ _ 45 0x10900999942502659090990264264191144259666664419905991026402666506440990266424264242666599026542419906499119199990902664242642426665419124666445999026424249990902666424906409599066641902566419909250906646666444664266659909024199664099510651999199090266566664599002665999091909002665999664242659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p129 : Checked t46 60902 :=
  ⟨blockTape _ _ 28 0x424099409966445902641994250642510266599065106424096665902564099109266599999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p130 : Checked t46 60901 :=
  ⟨blockSplit (L:=60901) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p128.exclusion) p129.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p131 : Checked t46 16382 :=
  ⟨blockJump (M:=60901) (by decide +kernel) p130.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p132 : Checked t47 16382 :=
  ⟨blockTape _ _ 35 0x109419642509650942409999009990264191110599999906444419965990945026424666642501990599999025941914099642509099641919999909099424099964099090902666651109599996666502594250659026519999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p133 : Checked t47 16381 :=
  ⟨blockSplit (L:=16381) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p131.exclusion) p132.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p134 : Checked t47 15584 :=
  ⟨blockJump (M:=16381) (by decide +kernel) p133.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p135 : Checked t48 15584 :=
  ⟨blockTape _ _ 32 0x42490649909090909999096425096424096642500902664416649990966644099942505902650646665999990259999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p136 : Checked t48 15583 :=
  ⟨blockSplit (L:=15583) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p134.exclusion) p135.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p137 : Checked t48 12242 :=
  ⟨blockJump (M:=15583) (by decide +kernel) p136.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p138 : Checked t49 12242 :=
  ⟨blockTape _ _ 8 0x102640999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p139 : Checked t49 12241 :=
  ⟨blockSplit (L:=12241) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p137.exclusion) p138.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p140 : Checked t49 8192 :=
  ⟨blockJump (M:=12241) (by decide +kernel) p139.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p141 : Checked t50 8192 :=
  ⟨blockTape _ _ 8 0x4090999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p142 : Checked t50 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p140.exclusion) p141.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p143 : Checked t50 6122 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p142.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p144 : Checked t51 6122 :=
  ⟨blockTape _ _ 6 0x4099 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p145 : Checked t51 6121 :=
  ⟨blockSplit (L:=6121) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p143.exclusion) p144.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p146 : Checked t51 3062 :=
  ⟨blockJump (M:=6121) (by decide +kernel) p145.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p147 : Checked t52 3062 :=
  ⟨blockTape _ _ 2 0x4 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p148 : Checked t52 3061 :=
  ⟨blockSplit (L:=3061) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p146.exclusion) p147.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p149 : Checked t52 1532 :=
  ⟨blockJump (M:=3061) (by decide +kernel) p148.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p150 : Checked t53 1532 :=
  ⟨blockTape _ _ 2 0x4 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p151 : Checked t53 1531 :=
  ⟨blockSplit (L:=1531) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p149.exclusion) p150.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p152 : Checked t53 824 :=
  ⟨blockJump (M:=1531) (by decide +kernel) p151.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p153 : Checked t54 824 :=
  ⟨blockTape _ _ 2 0x4 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p154 : Checked t54 823 :=
  ⟨blockSplit (L:=823) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p152.exclusion) p153.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p155 : Checked t54 752 :=
  ⟨blockJump (M:=823) (by decide +kernel) p154.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p156 : Checked t54 751 :=
  ⟨blockSplit (L:=751) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p127.exclusion) p155.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p157 : Checked t54 488 :=
  ⟨blockJump (M:=751) (by decide +kernel) p156.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p158 : Checked t55 488 :=
  ⟨blockTape _ _ 41 0x4240990090099999100266642402640990640994194250264025966599999999999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p159 : Checked t55 487 :=
  ⟨blockSplit (L:=487) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p157.exclusion) p158.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p160 : Checked t55 384 :=
  ⟨blockJump (M:=487) (by decide +kernel) p159.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p161 : Checked t56 384 :=
  ⟨blockTape _ _ 23 0x40266492424241999099099902642409024026666659999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p162 : Checked t56 383 :=
  ⟨blockSplit (L:=383) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p160.exclusion) p161.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p163 : Checked t56 282 :=
  ⟨blockJump (M:=383) (by decide +kernel) p162.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p164 : Checked t56 281 :=
  ⟨blockSplit (L:=281) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p96.exclusion) p163.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p165 : Checked t56 192 :=
  ⟨blockJump (M:=281) (by decide +kernel) p164.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p166 : Checked t56 191 :=
  ⟨blockSplit (L:=191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p95.exclusion) p165.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p167 : Checked t56 104 :=
  ⟨blockJump (M:=191) (by decide +kernel) p166.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p168 : Checked t57 3302 :=
  ⟨blockTape _ _ 48 0x100266424190906640265642409140990199909416424264099066659090926424664246466424999902426424199966659966666664025990959990242424199999102419965999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p169 : Checked t58 3302 :=
  ⟨blockTape _ _ 51 0x1026424242664242642409990264240265999999902642424240959999909099090199990264240990999900666402664165999902590940266465990096590650925090902666402666590909066644099064099441909109442426599999666666406665999902564099590959065999990099909095999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p170 : Checked t58 3301 :=
  ⟨blockSplit (L:=3301) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p168.exclusion) p169.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p171 : Checked t58 752 :=
  ⟨blockJump (M:=3301) (by decide +kernel) p170.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p172 : Checked t59 752 :=
  ⟨blockTape _ _ 7 0x10925 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p173 : Checked t59 751 :=
  ⟨blockSplit (L:=751) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p171.exclusion) p172.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p174 : Checked t59 488 :=
  ⟨blockJump (M:=751) (by decide +kernel) p173.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p175 : Checked t60 488 :=
  ⟨blockTape _ _ 11 0x109442642659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p176 : Checked t60 487 :=
  ⟨blockSplit (L:=487) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p174.exclusion) p175.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p177 : Checked t60 192 :=
  ⟨blockJump (M:=487) (by decide +kernel) p176.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p178 : Checked t61 192 :=
  ⟨blockTape _ _ 21 0x102649090926499026640265902409919966641991026599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p179 : Checked t61 191 :=
  ⟨blockSplit (L:=191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p177.exclusion) p178.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p180 : Checked t61 128 :=
  ⟨blockJump (M:=191) (by decide +kernel) p179.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p181 : Checked t62 128 :=
  ⟨blockTape _ _ 10 0x4249249 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p182 : Checked t62 127 :=
  ⟨blockSplit (L:=127) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p180.exclusion) p181.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p183 : Checked t62 104 :=
  ⟨blockJump (M:=127) (by decide +kernel) p182.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p184 : Checked t62 103 :=
  ⟨blockSplit (L:=103) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p167.exclusion) p183.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p185 : Checked t62 74 :=
  ⟨blockJump (M:=103) (by decide +kernel) p184.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p186 : Checked t62 73 :=
  ⟨blockSplit (L:=73) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p73.exclusion) p185.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p187 : Checked t62 62 :=
  ⟨blockJump (M:=73) (by decide +kernel) p186.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p188 : Checked t63 7934 :=
  ⟨blockTape _ _ 24 0x10910999090940266599909096440996640994059964244099642599919906665 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p189 : Checked t64 7934 :=
  ⟨blockTape _ _ 43 0x1090950909966409950066590659990902664240999942519006409664250901999665999266424249009999909240266640990266409099990242664250264094191094666515999999999019900999094099040659999999009990942409999900999409409909909066409666504250902664240999965996409642542405999191919919999909599040659664250099644510266590265999906441911996666666659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p190 : Checked t64 7933 :=
  ⟨blockSplit (L:=7933) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p188.exclusion) p189.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p191 : Checked t64 3968 :=
  ⟨blockJump (M:=7933) (by decide +kernel) p190.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p192 : Checked t65 7874 :=
  ⟨blockTape _ _ 42 0x10264240265019906440165999996599094419640259664666641909424166502652424265009990909099990199064241025965999994464242651096409949964199909099499911909025991192664240966599999990259642506424009999996599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p193 : Checked t66 16382 :=
  ⟨blockTape _ _ 24 0x1090990199009094419999966640099665102659096664242642490902664990924250965025642566409142666666659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p194 : Checked t67 18014 :=
  ⟨blockTape _ _ 31 0x424099090999909099090266409905999990941901999900666406409599991999064009999900959919264440266402666590099910640999994099424095990259059996666409666419199900999019025910905999999902490926590909964424166666402599090664026644099090666664250902664190901999999996424249966410642599999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p195 : Checked t68 18014 :=
  ⟨blockTape _ _ 31 0x41940099994099094099001996599996409099909006666402664142502591999990425990999990099090664250199109665909026566666514242566640994102656642459999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p196 : Checked t68 18013 :=
  ⟨blockSplit (L:=18013) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p194.exclusion) p195.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p197 : Checked t68 16382 :=
  ⟨blockJump (M:=18013) (by decide +kernel) p196.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p198 : Checked t68 16381 :=
  ⟨blockSplit (L:=16381) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p193.exclusion) p197.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p199 : Checked t68 9344 :=
  ⟨blockJump (M:=16381) (by decide +kernel) p198.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p200 : Checked t69 13184 :=
  ⟨blockTape _ _ 33 0x109425096590264240099999906402664190902642419999999909009999002666402664250199105900996659999990264250640666664250264166640942599999964099066424096644116666659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p201 : Checked t70 13184 :=
  ⟨blockTape _ _ 48 0x424250259094099666425096599094240966641964099026642409990902666650099902642502641666664026642500659919990941024990641990264242426664026642424199999090266409909026666409909099909066419166666665991991165999425910259026590906659999090026599904640990266419106666650666459919999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p202 : Checked t70 13183 :=
  ⟨blockSplit (L:=13183) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p200.exclusion) p201.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p203 : Checked t70 9344 :=
  ⟨blockJump (M:=13183) (by decide +kernel) p202.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p204 : Checked t70 9343 :=
  ⟨blockSplit (L:=9343) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p199.exclusion) p203.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p205 : Checked t70 9008 :=
  ⟨blockJump (M:=9343) (by decide +kernel) p204.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p206 : Checked t71 9008 :=
  ⟨blockTape _ _ 14 0x4240999002666410965999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p207 : Checked t71 9007 :=
  ⟨blockSplit (L:=9007) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p205.exclusion) p206.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p208 : Checked t71 8192 :=
  ⟨blockJump (M:=9007) (by decide +kernel) p207.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p209 : Checked t72 8192 :=
  ⟨blockTape _ _ 16 0x40990902664009999009659999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p210 : Checked t72 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p208.exclusion) p209.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p211 : Checked t72 7874 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p210.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p212 : Checked t72 7873 :=
  ⟨blockSplit (L:=7873) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p192.exclusion) p211.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p213 : Checked t72 3968 :=
  ⟨blockJump (M:=7873) (by decide +kernel) p212.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p214 : Checked t72 3967 :=
  ⟨blockSplit (L:=3967) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p191.exclusion) p213.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p215 : Checked t72 564 :=
  ⟨blockJump (M:=3967) (by decide +kernel) p214.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p216 : Checked t73 7874 :=
  ⟨blockTape _ _ 22 0x409944259064409901999994402596642599965 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p217 : Checked t74 8192 :=
  ⟨blockTape _ _ 38 0x42490990264090266664902409909099999009999990026664099902426642409990264009999900266642406640964504242659090994599999999999094026640911999999990240999909424099999090266412640909999024099990910664244424194666666666642406642424099999019909091066666665026419905914424966640965910919999064196409664245999999002666509026419199901990999910966665 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p218 : Checked t75 8192 :=
  ⟨blockTape _ _ 31 0x42426464250965026542451025640990909026666599991642509099094199026509425999999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p219 : Checked t75 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p217.exclusion) p218.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p220 : Checked t75 7874 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p219.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p221 : Checked t75 7873 :=
  ⟨blockSplit (L:=7873) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p216.exclusion) p220.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p222 : Checked t75 2468 :=
  ⟨blockJump (M:=7873) (by decide +kernel) p221.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p223 : Checked t76 16382 :=
  ⟨blockTape _ _ 25 0x1092424664249912490964240999190264096659026425090996666425096424066659910265090990919199092425666664090909999665 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p224 : Checked t77 524288 :=
  ⟨blockTape _ _ 34 0x10099909419102666590901999416419909599092406425906666666425059140909599996402665990265091066644199199642599106640990900099996666419090242409999942426402664026666409906641906666666424196640099964464242659999199026501991102596642599990590241599942511026596645999199 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p225 : Checked t78 524288 :=
  ⟨blockTape _ _ 30 0x442409902402659999990090266640664242416664244664065999999906402664241916664190199126640994095266666409026664019990264024096659990966642406599091025909425996666664442441659990099641999906402664099025906666651999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p226 : Checked t78 524287 :=
  ⟨blockSplit (L:=524287) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p224.exclusion) p225.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p227 : Checked t78 131072 :=
  ⟨blockJump (M:=524287) (by decide +kernel) p226.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p228 : Checked t79 157952 :=
  ⟨blockTape _ _ 33 0x102419990426664090199990640266425026424999910990666666424066640241999902640996664009999024065999009994099666409910666424099966442499109990649909025090996599666419040966664194241664000996599999902650909466425199906424199906666640991166409949910266519901990264191666519999442499092642410265966599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p229 : Checked t80 157952 :=
  ⟨blockTape _ _ 28 0x101926509090902666409999026490264026599090026666409909440999092666424096659990099640910666651999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p230 : Checked t80 157951 :=
  ⟨blockSplit (L:=157951) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p228.exclusion) p229.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p231 : Checked t80 131072 :=
  ⟨blockJump (M:=157951) (by decide +kernel) p230.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p232 : Checked t80 131071 :=
  ⟨blockSplit (L:=131071) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p227.exclusion) p231.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p233 : Checked t80 18542 :=
  ⟨blockJump (M:=131071) (by decide +kernel) p232.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p234 : Checked t81 18542 :=
  ⟨blockTape _ _ 12 0x1090990264066665 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p235 : Checked t81 18541 :=
  ⟨blockSplit (L:=18541) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p233.exclusion) p234.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p236 : Checked t81 16382 :=
  ⟨blockJump (M:=18541) (by decide +kernel) p235.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p237 : Checked t81 16381 :=
  ⟨blockSplit (L:=16381) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p223.exclusion) p236.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p238 : Checked t81 8192 :=
  ⟨blockJump (M:=16381) (by decide +kernel) p237.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p239 : Checked t82 8192 :=
  ⟨blockTape _ _ 32 0x424902650940099959659110466424259091901990640964259266666659990959 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p240 : Checked t82 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p238.exclusion) p239.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p241 : Checked t82 7934 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p240.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p242 : Checked t83 7934 :=
  ⟨blockTape _ _ 36 0x109099099090664095990950900999959009664190944190266659990090266659009996659009990099940640990266664250924066416664190259909066599009964466464464099599999990940266442402659914666664249025909664250909641906650259094566599910902599199999966442425024665991026590909265064241999025902426594425666641966665999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p243 : Checked t83 7933 :=
  ⟨blockSplit (L:=7933) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p241.exclusion) p242.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p244 : Checked t83 3968 :=
  ⟨blockJump (M:=7933) (by decide +kernel) p243.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p245 : Checked t84 3968 :=
  ⟨blockTape _ _ 26 0x4249090264990199990909106664240259666664242424199909109424264242590259664242499094256425999999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p246 : Checked t84 3967 :=
  ⟨blockSplit (L:=3967) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p244.exclusion) p245.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p247 : Checked t84 2468 :=
  ⟨blockJump (M:=3967) (by decide +kernel) p246.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p248 : Checked t84 2467 :=
  ⟨blockSplit (L:=2467) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p222.exclusion) p247.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p249 : Checked t84 618 :=
  ⟨blockJump (M:=2467) (by decide +kernel) p248.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p250 : Checked t85 744 :=
  ⟨blockTape _ _ 18 0x402649942490264099099900999019999965 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p251 : Checked t86 6008 :=
  ⟨blockTape _ _ 36 0x11491902650199990909265050902496642509099026642409990910999909199902646664242640265090996599090996666664024599664099664025999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p252 : Checked t87 18542 :=
  ⟨blockTape _ _ 27 0x10924242419002666666400999640266419425990599990026659006664099425992666514199264099424065990244259964099424999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p253 : Checked t88 18542 :=
  ⟨blockTape _ _ 39 0x102642650026664026640266500994250265094424199664241994191991199999110666641666641959999424424099902665902642651999024665109909266424099940664264199990099264244025999199909026409659166642464409942426406659999094099666425091190966424966419666424499099064445991666419599999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p254 : Checked t88 18541 :=
  ⟨blockSplit (L:=18541) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p252.exclusion) p253.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p255 : Checked t88 8192 :=
  ⟨blockJump (M:=18541) (by decide +kernel) p254.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p256 : Checked t89 8192 :=
  ⟨blockTape _ _ 15 0x40664102565999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p257 : Checked t89 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p255.exclusion) p256.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p258 : Checked t89 6008 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p257.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p259 : Checked t89 6007 :=
  ⟨blockSplit (L:=6007) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p251.exclusion) p258.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p260 : Checked t89 1488 :=
  ⟨blockJump (M:=6007) (by decide +kernel) p259.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p261 : Checked t90 6008 :=
  ⟨blockTape _ _ 24 0x10264249240990242666665091909406666409940025996664166450659999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p262 : Checked t91 6092 :=
  ⟨blockTape _ _ 38 0x104990990909066640999909240990266409999024666409900999909090266642502641409642400999599999999902590940599999994249094259096642509640266519990265065902659090909094095909019996666444190964242644242659659999940990914099090926641902599019966666590942502649099642490924664426426426424166426499996664191425094026640666596419099425095999999965 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p263 : Checked t92 186248 :=
  ⟨blockTape _ _ 11 0x444464999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p264 : Checked t93 210944 :=
  ⟨blockTape _ _ 29 0x11424909242466424264096424409999996641916424999090990264096664242642419990909994425191199999109642444666642510964259919910966664424242666590902664250966599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p265 : Checked t94 2979968 :=
  ⟨blockTape _ _ 18 0x10940991099026419199996406649199 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p266 : Checked t95 2979968 :=
  ⟨blockTape _ _ 33 0x424026664019990641990909009999909009999009990910999909091990966666664250264099909026665909090266640990901999990264244199999440266640990909909164249065999990909112666425090599025665906459999090264241666642424096599199025919990909145999094409995990942566445999090990199066425425999091990259094419909991059999910964259091944666664096499999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p267 : Checked t95 2979967 :=
  ⟨blockSplit (L:=2979967) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p265.exclusion) p266.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p268 : Checked t95 524288 :=
  ⟨blockJump (M:=2979967) (by decide +kernel) p267.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p269 : Checked t96 524288 :=
  ⟨blockTape _ _ 3 0x11 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p270 : Checked t96 524287 :=
  ⟨blockSplit (L:=524287) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p268.exclusion) p269.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p271 : Checked t96 240608 :=
  ⟨blockJump (M:=524287) (by decide +kernel) p270.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p272 : Checked t97 240608 :=
  ⟨blockTape _ _ 33 0x424241990999019990096645910266424099026664099424264099902642409999026406666640990266424099990909099902642426664240666406640990099999999999964066599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p273 : Checked t97 240607 :=
  ⟨blockSplit (L:=240607) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p271.exclusion) p272.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p274 : Checked t97 210944 :=
  ⟨blockJump (M:=240607) (by decide +kernel) p273.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p275 : Checked t97 210943 :=
  ⟨blockSplit (L:=210943) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p264.exclusion) p274.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p276 : Checked t97 186248 :=
  ⟨blockJump (M:=210943) (by decide +kernel) p275.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p277 : Checked t97 186247 :=
  ⟨blockSplit (L:=186247) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p263.exclusion) p276.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p278 : Checked t97 131072 :=
  ⟨blockJump (M:=186247) (by decide +kernel) p277.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p279 : Checked t98 131072 :=
  ⟨blockTape _ _ 28 0x10902640999910902666644190199999094196409966409906642409590264099090666650264259066666440996664094242596664095999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p280 : Checked t98 131071 :=
  ⟨blockSplit (L:=131071) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p278.exclusion) p279.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p281 : Checked t98 16382 :=
  ⟨blockJump (M:=131071) (by decide +kernel) p280.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p282 : Checked t99 16382 :=
  ⟨blockTape _ _ 8 0x4250965 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p283 : Checked t99 16381 :=
  ⟨blockSplit (L:=16381) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p281.exclusion) p282.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p284 : Checked t99 8192 :=
  ⟨blockJump (M:=16381) (by decide +kernel) p283.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p285 : Checked t100 8192 :=
  ⟨blockTape _ _ 42 0x4245009991909402650199440990909995902642426642424990924194442641999640996666599990959919999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p286 : Checked t100 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p284.exclusion) p285.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p287 : Checked t100 6092 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p286.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p288 : Checked t100 6091 :=
  ⟨blockSplit (L:=6091) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p262.exclusion) p287.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p289 : Checked t100 6008 :=
  ⟨blockJump (M:=6091) (by decide +kernel) p288.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p290 : Checked t100 6007 :=
  ⟨blockSplit (L:=6007) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p261.exclusion) p289.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p291 : Checked t100 1524 :=
  ⟨blockJump (M:=6007) (by decide +kernel) p290.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p292 : Checked t101 4944 :=
  ⟨blockTape _ _ 53 0x4242426642409642424266510990642542441910199996640994666665990900266664402666409909424099999065009664441664424242425026419142426599966642540959095999991019640994242426642426424266659966666640990265190966666659990909510266564099090266640990902566665902642424096664244259910902599642424240999664241910599966664241909599999424190959999902650902665999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p293 : Checked t102 131072 :=
  ⟨blockTape _ _ 38 0x10902664096424242664240999902665109640911999244096425926666664256424264240999910999090909990909409966640964666409909190196664241990259102656591096666406591990640965109099901999425059902591096599199991902566664426409645990264095999909240991909409666644642566442646644256644659909094251442406665999990664400999966644642419902590966645999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p294 : Checked t103 149504 :=
  ⟨blockTape _ _ 33 0x1090264266424095991919909242642499126424466441999124259990909924664426419909065990656424909909246466664491190256425405964250666466646664092599906642490990099066664902642466644264252664590924909644919909425911999094266449116645101999999911919999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p295 : Checked t104 210944 :=
  ⟨blockTape _ _ 24 0x1064242466424419599164242426642426642446642466641909646659994242426642426642446642466641909646659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p296 : Checked t105 210944 :=
  ⟨blockTape _ _ 36 0x40264066665090264240990666642426424459919999026424266424590265909099099090990666409909066644664096464424199666642490941966424466466450906642426656664240942596644191999909425942426509999999910264099025990259094249090999026442426540664266666409966642426526666502590909949999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p297 : Checked t105 210943 :=
  ⟨blockSplit (L:=210943) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p295.exclusion) p296.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p298 : Checked t105 149504 :=
  ⟨blockJump (M:=210943) (by decide +kernel) p297.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p299 : Checked t105 149503 :=
  ⟨blockSplit (L:=149503) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p294.exclusion) p298.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p300 : Checked t105 131072 :=
  ⟨blockJump (M:=149503) (by decide +kernel) p299.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p301 : Checked t105 131071 :=
  ⟨blockSplit (L:=131071) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p293.exclusion) p300.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p302 : Checked t105 63464 :=
  ⟨blockJump (M:=131071) (by decide +kernel) p301.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p303 : Checked t106 1015424 :=
  ⟨blockTape _ _ 33 0x10924242499026664099424099902642406666424064425996644425909666665990099909090999902664099090926642424990919116442590196519999990259199902644199902590916646664246426424166441999166419142506666425642502659991664246409659094259999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p304 : Checked t107 1015424 :=
  ⟨blockTape _ _ 30 0x1109126590590265991242419909909066650644009965999091909094242659964409964241994442599025999966466664250902664264240999026424249999090666642419909025990646666599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p305 : Checked t107 1015423 :=
  ⟨blockSplit (L:=1015423) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p303.exclusion) p304.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p306 : Checked t107 524288 :=
  ⟨blockJump (M:=1015423) (by decide +kernel) p305.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p307 : Checked t108 524288 :=
  ⟨blockTape _ _ 31 0x102640990902664066419009959999990909090199999009964026650902652409966466640664509109425026419199991025666666644096599999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p308 : Checked t108 524287 :=
  ⟨blockSplit (L:=524287) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p306.exclusion) p307.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p309 : Checked t108 131072 :=
  ⟨blockJump (M:=524287) (by decide +kernel) p308.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p310 : Checked t109 131072 :=
  ⟨blockTape _ _ 23 0x40994090099999090264026664105999064442599999999100999064190901966666650199191999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p311 : Checked t109 131071 :=
  ⟨blockSplit (L:=131071) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p309.exclusion) p310.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p312 : Checked t109 74168 :=
  ⟨blockJump (M:=131071) (by decide +kernel) p311.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p313 : Checked t110 210944 :=
  ⟨blockTape _ _ 39 0x402664190909910266440959999909090966424240999906501964240990666509065910926510965966666424424265990599026490099909990259909091991250265442642419199964241996664664066599999944642442426599059999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p314 : Checked t111 210944 :=
  ⟨blockTape _ _ 33 0x100266651009990426642424099910266666664019990902640666642425909066444909092651991259990651966640990265910259906441666642511909241946665910994645999094242641996511999906424264940990664099026664242640990666642419996644942409990199906599999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p315 : Checked t111 210943 :=
  ⟨blockSplit (L:=210943) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p313.exclusion) p314.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p316 : Checked t111 149504 :=
  ⟨blockJump (M:=210943) (by decide +kernel) p315.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p317 : Checked t112 149504 :=
  ⟨blockTape _ _ 17 0x4250902666425064026666642502641066409999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p318 : Checked t112 149503 :=
  ⟨blockSplit (L:=149503) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p316.exclusion) p317.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p319 : Checked t112 131072 :=
  ⟨blockJump (M:=149503) (by decide +kernel) p318.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p320 : Checked t113 131072 :=
  ⟨blockTape _ _ 14 0x42419900999094240999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p321 : Checked t113 131071 :=
  ⟨blockSplit (L:=131071) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p319.exclusion) p320.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p322 : Checked t113 74168 :=
  ⟨blockJump (M:=131071) (by decide +kernel) p321.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p323 : Checked t113 74167 :=
  ⟨blockSplit (L:=74167) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p312.exclusion) p322.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p324 : Checked t113 63464 :=
  ⟨blockJump (M:=74167) (by decide +kernel) p323.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p325 : Checked t113 63463 :=
  ⟨blockSplit (L:=63463) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p302.exclusion) p324.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p326 : Checked t113 8192 :=
  ⟨blockJump (M:=63463) (by decide +kernel) p325.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p327 : Checked t114 8192 :=
  ⟨blockTape _ _ 23 0x409909419094099666640259664242650199009959910265900999649990195940990966664250199650909090646665999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p328 : Checked t114 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p326.exclusion) p327.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p329 : Checked t114 7934 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p328.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p330 : Checked t115 9344 :=
  ⟨blockTape _ _ 30 0x109026654409909019990902566416409966666509009966599009990902599059094025999909419909191096644966666419064259909424250641940990666666409959902590924902649109964664099099066466666642426502650902665902642424265025999964244991490906650916666509641642599964190665999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p331 : Checked t116 16382 :=
  ⟨blockTape _ _ 19 0x110265904242666590199642442406665990066591094426666659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p332 : Checked t117 16382 :=
  ⟨blockTape _ _ 42 0x42509009999009990264250264090666666664425064026666642509026664242440659990259094251066425919999994666659025090266664424199911019990199026442402659999900999064026591026650942509066599999902591094026564250264242665966642440656599990902599424199409264249111664666599999994026640964425025644242659666424025659999966659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p333 : Checked t117 16381 :=
  ⟨blockSplit (L:=16381) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p331.exclusion) p332.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p334 : Checked t117 13184 :=
  ⟨blockJump (M:=16381) (by decide +kernel) p333.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p335 : Checked t118 18542 :=
  ⟨blockTape _ _ 10 0x42409995 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p336 : Checked t119 126944 :=
  ⟨blockTape _ _ 7 0x109159 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p337 : Checked t120 131072 :=
  ⟨blockTape _ _ 35 0x101964194099099026409999424240999909026642424266409909111199999999090901999909019990646466664099064419999064419990640965906599990264066641909066644199064666641909066642419906459991059919090994190924519996590909959990264240659990664425999966424426642426424266642419909026665026409909066664246666409909090666650909642599999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p338 : Checked t121 131072 :=
  ⟨blockTape _ _ 21 0x425091059911026640991664241991119919999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p339 : Checked t121 131071 :=
  ⟨blockSplit (L:=131071) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p337.exclusion) p338.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p340 : Checked t121 126944 :=
  ⟨blockJump (M:=131071) (by decide +kernel) p339.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p341 : Checked t121 126943 :=
  ⟨blockSplit (L:=126943) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p336.exclusion) p340.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p342 : Checked t121 26162 :=
  ⟨blockJump (M:=126943) (by decide +kernel) p341.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p343 : Checked t122 26162 :=
  ⟨blockTape _ _ 11 0x424099909026665 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p344 : Checked t122 26161 :=
  ⟨blockSplit (L:=26161) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p342.exclusion) p343.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p345 : Checked t122 24572 :=
  ⟨blockJump (M:=26161) (by decide +kernel) p344.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p346 : Checked t123 24572 :=
  ⟨blockTape _ _ 16 0x425026502642409666599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p347 : Checked t123 24571 :=
  ⟨blockSplit (L:=24571) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p345.exclusion) p346.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p348 : Checked t123 18542 :=
  ⟨blockJump (M:=24571) (by decide +kernel) p347.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p349 : Checked t123 18541 :=
  ⟨blockSplit (L:=18541) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p335.exclusion) p348.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p350 : Checked t123 16382 :=
  ⟨blockJump (M:=18541) (by decide +kernel) p349.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p351 : Checked t124 16382 :=
  ⟨blockTape _ _ 15 0x4191094242659990099599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p352 : Checked t124 16381 :=
  ⟨blockSplit (L:=16381) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p350.exclusion) p351.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p353 : Checked t124 13184 :=
  ⟨blockJump (M:=16381) (by decide +kernel) p352.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p354 : Checked t124 13183 :=
  ⟨blockSplit (L:=13183) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p334.exclusion) p353.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p355 : Checked t124 9344 :=
  ⟨blockJump (M:=13183) (by decide +kernel) p354.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p356 : Checked t124 9343 :=
  ⟨blockSplit (L:=9343) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p330.exclusion) p355.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p357 : Checked t124 8192 :=
  ⟨blockJump (M:=9343) (by decide +kernel) p356.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p358 : Checked t125 8192 :=
  ⟨blockTape _ _ 12 0x40266402664095999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p359 : Checked t125 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p357.exclusion) p358.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p360 : Checked t125 7934 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p359.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p361 : Checked t125 7933 :=
  ⟨blockSplit (L:=7933) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p329.exclusion) p360.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p362 : Checked t125 6144 :=
  ⟨blockJump (M:=7933) (by decide +kernel) p361.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p363 : Checked t126 262112 :=
  ⟨blockTape _ _ 9 0x1025919 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p364 : Checked t127 316392 :=
  ⟨blockTape _ _ 9 0x419111999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p365 : Checked t128 576672 :=
  ⟨blockTape _ _ 6 0x1065 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p366 : Checked t129 761568 :=
  ⟨blockTape _ _ 23 0x114242440264159966659909024266411599990911019966651999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p367 : Checked t130 780288 :=
  ⟨blockTape _ _ 13 0x1064259059442466599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p368 : Checked t131 786432 :=
  ⟨blockTape _ _ 17 0x114196409901966591119914242659905909090999106665999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p369 : Checked t132 786432 :=
  ⟨blockTape _ _ 29 0x4490941999026490909909990640265905966641919096441599066642490926426419909094990242656659024265641901999666664099099425019659902644266424251999019640964099424999090996666442642409901966664099025990949092424649901966599906505964424199666442590944199642424991249119266424251999666664251424259419990999094242594199906664240990259994190664256640995999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p370 : Checked t132 786431 :=
  ⟨blockSplit (L:=786431) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p368.exclusion) p369.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p371 : Checked t132 780288 :=
  ⟨blockJump (M:=786431) (by decide +kernel) p370.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p372 : Checked t132 780287 :=
  ⟨blockSplit (L:=780287) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p367.exclusion) p371.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p373 : Checked t132 761568 :=
  ⟨blockJump (M:=780287) (by decide +kernel) p372.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p374 : Checked t132 761567 :=
  ⟨blockSplit (L:=761567) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p366.exclusion) p373.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p375 : Checked t132 576672 :=
  ⟨blockJump (M:=761567) (by decide +kernel) p374.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p376 : Checked t132 576671 :=
  ⟨blockSplit (L:=576671) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p365.exclusion) p375.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p377 : Checked t132 524288 :=
  ⟨blockJump (M:=576671) (by decide +kernel) p376.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p378 : Checked t133 524288 :=
  ⟨blockTape _ _ 26 0x409909090266664099009902590166666664190244259999900666641990264025909199999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p379 : Checked t133 524287 :=
  ⟨blockSplit (L:=524287) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p377.exclusion) p378.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p380 : Checked t133 316392 :=
  ⟨blockJump (M:=524287) (by decide +kernel) p379.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p381 : Checked t133 316391 :=
  ⟨blockSplit (L:=316391) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p364.exclusion) p380.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p382 : Checked t133 262112 :=
  ⟨blockJump (M:=316391) (by decide +kernel) p381.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p383 : Checked t133 262111 :=
  ⟨blockSplit (L:=262111) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p363.exclusion) p382.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p384 : Checked t133 13184 :=
  ⟨blockJump (M:=262111) (by decide +kernel) p383.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p385 : Checked t134 63464 :=
  ⟨blockTape _ _ 34 0x4409990664199190941919090996645909246419912566425409909909099909240990999091999090990264266410996641999019926499909099240990909990266426650909906419191999199909242409990666506419666644240966409966644099026640990259990641099666419999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p386 : Checked t135 79104 :=
  ⟨blockTape _ _ 7 0x10265 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p387 : Checked t136 131072 :=
  ⟨blockTape _ _ 40 0x1092490924926419909249249242426424909266424199901999019991909059999019106424265999999024026666504419996664099466409059996440964099409901990910909966664090995909500990266509099090999644099902642424666640990919994490664264666642502659666419026590909909009999909099909026642424266424264249064666664240999994191999090990902666424266566666659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p388 : Checked t137 131072 :=
  ⟨blockTape _ _ 24 0x424909092492649902599059919106599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p389 : Checked t137 131071 :=
  ⟨blockSplit (L:=131071) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p387.exclusion) p388.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p390 : Checked t137 79104 :=
  ⟨blockJump (M:=131071) (by decide +kernel) p389.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p391 : Checked t137 79103 :=
  ⟨blockSplit (L:=79103) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p386.exclusion) p390.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p392 : Checked t137 63464 :=
  ⟨blockJump (M:=79103) (by decide +kernel) p391.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p393 : Checked t137 63463 :=
  ⟨blockSplit (L:=63463) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p385.exclusion) p392.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p394 : Checked t137 16382 :=
  ⟨blockJump (M:=63463) (by decide +kernel) p393.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p395 : Checked t138 63464 :=
  ⟨blockTape _ _ 28 0x4249240990909099990909109999909102666642424241999999026424241999090664096466440665902599999909191909642490926425909066425990944419999910664666424259164199106666440966664251066459991199 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p396 : Checked t139 63464 :=
  ⟨blockTape _ _ 34 0x409099924199024266640924994490924926424924099099192426666425909409904166666640264019999942424191099991099026444196666424099909009966416425999109425419666409966419999909026424066666424099101999990265065990596666665 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p397 : Checked t139 63463 :=
  ⟨blockSplit (L:=63463) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p395.exclusion) p396.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p398 : Checked t139 52322 :=
  ⟨blockJump (M:=63463) (by decide +kernel) p397.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p399 : Checked t140 52322 :=
  ⟨blockTape _ _ 23 0x109242492650909264924249242409990266426649109026666659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p400 : Checked t140 52321 :=
  ⟨blockSplit (L:=52321) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p398.exclusion) p399.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p401 : Checked t140 26162 :=
  ⟨blockJump (M:=52321) (by decide +kernel) p400.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p402 : Checked t141 26162 :=
  ⟨blockTape _ _ 14 0x42490264990259902599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p403 : Checked t141 26161 :=
  ⟨blockSplit (L:=26161) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p401.exclusion) p402.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p404 : Checked t141 16382 :=
  ⟨blockJump (M:=26161) (by decide +kernel) p403.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p405 : Checked t141 16381 :=
  ⟨blockSplit (L:=16381) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p394.exclusion) p404.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p406 : Checked t141 13184 :=
  ⟨blockJump (M:=16381) (by decide +kernel) p405.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p407 : Checked t141 13183 :=
  ⟨blockSplit (L:=13183) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p384.exclusion) p406.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p408 : Checked t141 9344 :=
  ⟨blockJump (M:=13183) (by decide +kernel) p407.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p409 : Checked t142 9344 :=
  ⟨blockTape _ _ 45 0x109241990964242649099240964250265990642502565999909242499025996642426490964099424099249965902649090926499092424926642424992424924249249906664249252409924924941966664099409641966640066659999026509409909406640906425091019999666510911059090266541999999642409094242659966599999965909025991016409942402656644099091099994199106664199999996645059919999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p410 : Checked t142 9343 :=
  ⟨blockSplit (L:=9343) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p408.exclusion) p409.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p411 : Checked t142 8192 :=
  ⟨blockJump (M:=9343) (by decide +kernel) p410.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p412 : Checked t143 8192 :=
  ⟨blockTape _ _ 11 0x4242646424259199 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p413 : Checked t143 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p411.exclusion) p412.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p414 : Checked t143 7934 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p413.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p415 : Checked t144 7934 :=
  ⟨blockTape _ _ 23 0x109242499092424919909242490999902664249090990026666642424265096509025665999009959999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p416 : Checked t144 7933 :=
  ⟨blockSplit (L:=7933) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p414.exclusion) p415.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p417 : Checked t144 6144 :=
  ⟨blockJump (M:=7933) (by decide +kernel) p416.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p418 : Checked t144 6143 :=
  ⟨blockSplit (L:=6143) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p362.exclusion) p417.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p419 : Checked t144 6008 :=
  ⟨blockJump (M:=6143) (by decide +kernel) p418.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p420 : Checked t145 13184 :=
  ⟨blockTape _ _ 44 0x4026401999994242424426599092440999064251409590905996666659106644409999119064402640999599905666409256409909090999909026665666642426590966664242490264241666599094099090099914244199999996446450909909025999666466664026642409642666416664250900999964026644199910964026416659090266450942596650666419990909966642409990242659024265999909009966599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p421 : Checked t146 16382 :=
  ⟨blockTape _ _ 25 0x42419909425909402642440996666599940266514411996424666642599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p422 : Checked t147 24572 :=
  ⟨blockTape _ _ 34 0x40266509009999009990242666409099906500999090645999999965100999909105999064424099964190906641645990646645064664259190099999999905910941910659966640995999441909066499999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p423 : Checked t148 1048448 :=
  ⟨blockTape _ _ 33 0x4099419064191026666509025665999026409902641910909509109665999999909102599909424419599026545090665909242590199406649999999102665999090909026666409642590256442426419966664099090902666656664164250644199966425095999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p424 : Checked t149 1048448 :=
  ⟨blockTape _ _ 42 0x40994244409996659090664502659090900999994254241641666666659142409996409902640990644244099664099502642425109025996666599999990910196664250902599142419959909026651199106419094419966665999026424242666424426644264194166419119999994466666590259094250166446441999026426519999016642441999026519999991194099424199642409665999090995999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p425 : Checked t149 1048447 :=
  ⟨blockSplit (L:=1048447) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p423.exclusion) p424.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p426 : Checked t149 524288 :=
  ⟨blockJump (M:=1048447) (by decide +kernel) p425.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p427 : Checked t150 524288 :=
  ⟨blockTape _ _ 23 0x424241990196425091064416599999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p428 : Checked t150 524287 :=
  ⟨blockSplit (L:=524287) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p426.exclusion) p427.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p429 : Checked t150 131072 :=
  ⟨blockJump (M:=524287) (by decide +kernel) p428.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p430 : Checked t151 131072 :=
  ⟨blockTape _ _ 14 0x10940990240999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p431 : Checked t151 131071 :=
  ⟨blockSplit (L:=131071) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p429.exclusion) p430.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p432 : Checked t151 63464 :=
  ⟨blockJump (M:=131071) (by decide +kernel) p431.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p433 : Checked t152 63464 :=
  ⟨blockTape _ _ 11 0x10026665 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p434 : Checked t152 63463 :=
  ⟨blockSplit (L:=63463) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p432.exclusion) p433.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p435 : Checked t152 52322 :=
  ⟨blockJump (M:=63463) (by decide +kernel) p434.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p436 : Checked t153 52322 :=
  ⟨blockTape _ _ 7 0x44259 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p437 : Checked t153 52321 :=
  ⟨blockSplit (L:=52321) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p435.exclusion) p436.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p438 : Checked t153 26162 :=
  ⟨blockJump (M:=52321) (by decide +kernel) p437.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p439 : Checked t154 26162 :=
  ⟨blockTape _ _ 5 0x425 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p440 : Checked t154 26161 :=
  ⟨blockSplit (L:=26161) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p438.exclusion) p439.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p441 : Checked t154 24572 :=
  ⟨blockJump (M:=26161) (by decide +kernel) p440.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p442 : Checked t154 24571 :=
  ⟨blockSplit (L:=24571) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p422.exclusion) p441.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p443 : Checked t154 16382 :=
  ⟨blockJump (M:=24571) (by decide +kernel) p442.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p444 : Checked t154 16381 :=
  ⟨blockSplit (L:=16381) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p421.exclusion) p443.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p445 : Checked t154 13184 :=
  ⟨blockJump (M:=16381) (by decide +kernel) p444.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p446 : Checked t154 13183 :=
  ⟨blockSplit (L:=13183) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p420.exclusion) p445.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p447 : Checked t154 9344 :=
  ⟨blockJump (M:=13183) (by decide +kernel) p446.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p448 : Checked t155 18542 :=
  ⟨blockTape _ _ 18 0x11099402426566424265059096645999090990099902641999906466499 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p449 : Checked t156 190754 :=
  ⟨blockTape _ _ 16 0x11100996599026409994099659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p450 : Checked t157 3348482 :=
  ⟨blockTape _ _ 36 0x11090665909090266641909065666409644249590924240999940990909996409909099909099090999964242642426642419990906642419990644426599994191919906464646664099090999466599096659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p451 : Checked t158 8123384 :=
  ⟨blockTape _ _ 20 0x1090964256440999590264244999064425666424246642466466441910666590640666599909510990641966425026590249659106425999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p452 : Checked t159 8123384 :=
  ⟨blockTape _ _ 31 0x106409902666419026402599999009990264190640940990264242666596666644066640265910950099902642426665990924492644924190666642464664199999994109991096640964265090664244266644099909099090999990942426596424264241999090664191116666641919096641919199199664254250964409996425642426424199941919906464664665999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p453 : Checked t159 8123383 :=
  ⟨blockSplit (L:=8123383) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p451.exclusion) p452.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p454 : Checked t159 6152192 :=
  ⟨blockJump (M:=8123383) (by decide +kernel) p453.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p455 : Checked t160 6152192 :=
  ⟨blockTape _ _ 21 0x1119090990909994426424402659666599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p456 : Checked t160 6152191 :=
  ⟨blockSplit (L:=6152191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p454.exclusion) p455.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p457 : Checked t160 4194272 :=
  ⟨blockJump (M:=6152191) (by decide +kernel) p456.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p458 : Checked t161 4194272 :=
  ⟨blockTape _ _ 13 0x4190902650265999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p459 : Checked t161 4194271 :=
  ⟨blockSplit (L:=4194271) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p457.exclusion) p458.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p460 : Checked t161 3348482 :=
  ⟨blockJump (M:=4194271) (by decide +kernel) p459.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p461 : Checked t161 3348481 :=
  ⟨blockSplit (L:=3348481) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p450.exclusion) p460.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p462 : Checked t161 1048574 :=
  ⟨blockJump (M:=3348481) (by decide +kernel) p461.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p463 : Checked t162 1048574 :=
  ⟨blockTape _ _ 8 0x1090665 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p464 : Checked t162 1048573 :=
  ⟨blockSplit (L:=1048573) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p462.exclusion) p463.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p465 : Checked t162 1015424 :=
  ⟨blockJump (M:=1048573) (by decide +kernel) p464.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p466 : Checked t163 1015424 :=
  ⟨blockTape _ _ 19 0x442590901999424025966416409966599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p467 : Checked t163 1015423 :=
  ⟨blockSplit (L:=1015423) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p465.exclusion) p466.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p468 : Checked t163 786272 :=
  ⟨blockJump (M:=1015423) (by decide +kernel) p467.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p469 : Checked t164 786272 :=
  ⟨blockTape _ _ 11 0x4244259902599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p470 : Checked t164 786271 :=
  ⟨blockSplit (L:=786271) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p468.exclusion) p469.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p471 : Checked t164 524288 :=
  ⟨blockJump (M:=786271) (by decide +kernel) p470.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p472 : Checked t165 524288 :=
  ⟨blockTape _ _ 4 0x109 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p473 : Checked t165 524287 :=
  ⟨blockSplit (L:=524287) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p471.exclusion) p472.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p474 : Checked t165 381507 :=
  ⟨blockJump (M:=524287) (by decide +kernel) p473.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p475 : Checked t165 190754 :=
  ⟨blockJump (M:=381507) (by decide +kernel) p474.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p476 : Checked t165 190753 :=
  ⟨blockSplit (L:=190753) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p449.exclusion) p475.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p477 : Checked t165 131072 :=
  ⟨blockJump (M:=190753) (by decide +kernel) p476.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p478 : Checked t166 131072 :=
  ⟨blockTape _ _ 17 0x4250199644099090599994096425999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p479 : Checked t166 131071 :=
  ⟨blockSplit (L:=131071) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p477.exclusion) p478.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p480 : Checked t166 24572 :=
  ⟨blockJump (M:=131071) (by decide +kernel) p479.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p481 : Checked t167 24572 :=
  ⟨blockTape _ _ 12 0x4246406642665 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p482 : Checked t167 24571 :=
  ⟨blockSplit (L:=24571) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p480.exclusion) p481.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p483 : Checked t167 18542 :=
  ⟨blockJump (M:=24571) (by decide +kernel) p482.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p484 : Checked t167 18541 :=
  ⟨blockSplit (L:=18541) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p448.exclusion) p483.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p485 : Checked t167 16382 :=
  ⟨blockJump (M:=18541) (by decide +kernel) p484.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p486 : Checked t168 16382 :=
  ⟨blockTape _ _ 38 0x4250909199641940990940266440990900996666666500999064026644241090994419906666666441665999026502651664066506645999944241094999999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p487 : Checked t168 16381 :=
  ⟨blockSplit (L:=16381) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p485.exclusion) p486.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p488 : Checked t168 13184 :=
  ⟨blockJump (M:=16381) (by decide +kernel) p487.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p489 : Checked t169 13184 :=
  ⟨blockTape _ _ 35 0x10099909910266424265094099640994096409941942442566425419199026425909640265666666659999094194240994026659965999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p490 : Checked t169 13183 :=
  ⟨blockSplit (L:=13183) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p488.exclusion) p489.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p491 : Checked t169 9344 :=
  ⟨blockJump (M:=13183) (by decide +kernel) p490.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p492 : Checked t169 9343 :=
  ⟨blockSplit (L:=9343) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p447.exclusion) p491.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p493 : Checked t169 8192 :=
  ⟨blockJump (M:=9343) (by decide +kernel) p492.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p494 : Checked t170 8192 :=
  ⟨blockTape _ _ 10 0x409902641999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p495 : Checked t170 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p493.exclusion) p494.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p496 : Checked t170 7934 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p495.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p497 : Checked t171 7934 :=
  ⟨blockTape _ _ 23 0x102640990909099990909009666642440991025999599999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p498 : Checked t171 7933 :=
  ⟨blockSplit (L:=7933) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p496.exclusion) p497.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p499 : Checked t171 6144 :=
  ⟨blockJump (M:=7933) (by decide +kernel) p498.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p500 : Checked t172 6144 :=
  ⟨blockTape _ _ 31 0x1090990909924242649902642426666409902664099026640999026409664166640990909409659990264250941659002665650966664096599999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p501 : Checked t172 6143 :=
  ⟨blockSplit (L:=6143) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p499.exclusion) p500.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p502 : Checked t172 6008 :=
  ⟨blockJump (M:=6143) (by decide +kernel) p501.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p503 : Checked t172 6007 :=
  ⟨blockSplit (L:=6007) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p419.exclusion) p502.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p504 : Checked t172 4944 :=
  ⟨blockJump (M:=6007) (by decide +kernel) p503.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p505 : Checked t172 4943 :=
  ⟨blockSplit (L:=4943) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p292.exclusion) p504.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p506 : Checked t172 3968 :=
  ⟨blockJump (M:=4943) (by decide +kernel) p505.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p507 : Checked t173 3968 :=
  ⟨blockTape _ _ 27 0x424249099099902426664026641026666642424924902649990249092666424240999026409999902642409990902599009659094095966666666409902664099040265999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p508 : Checked t173 3967 :=
  ⟨blockSplit (L:=3967) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p506.exclusion) p507.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p509 : Checked t173 3047 :=
  ⟨blockJump (M:=3967) (by decide +kernel) p508.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p510 : Checked t173 1524 :=
  ⟨blockJump (M:=3047) (by decide +kernel) p509.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p511 : Checked t173 1523 :=
  ⟨blockSplit (L:=1523) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p291.exclusion) p510.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p512 : Checked t173 1488 :=
  ⟨blockJump (M:=1523) (by decide +kernel) p511.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p513 : Checked t173 1487 :=
  ⟨blockSplit (L:=1487) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p260.exclusion) p512.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p514 : Checked t173 752 :=
  ⟨blockJump (M:=1487) (by decide +kernel) p513.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p515 : Checked t174 762 :=
  ⟨blockTape _ _ 15 0x424264099009902666665 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p516 : Checked t175 1488 :=
  ⟨blockTape _ _ 19 0x4249090664166441265025990909909966665 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p517 : Checked t176 3968 :=
  ⟨blockTape _ _ 10 0x1026495 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p518 : Checked t177 5828 :=
  ⟨blockTape _ _ 31 0x1059009099991090666409090199999425101659910264199644642464196640996666440596666664090999019025902441999666650240999666659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p519 : Checked t178 63488 :=
  ⟨blockTape _ _ 32 0x1026502642402664199999101990909106666665025905990666640641910259999942642566402664199026410999906406641919990902599199909066416425666650926641090199999024096666424190910264190966666640659059990259059419106599664026599142419942599990941940990909419599909464502596424446666666666510906650966664019990266406646440964259990265999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p520 : Checked t179 131072 :=
  ⟨blockTape _ _ 36 0x10940926442426426666440199902666424066402664240990916666642419059451999999909040241999999094099664099026424264099102666666599001999900199996419190265019902646659909009990099911019964244096666666659990099906599990026642441999994464194250256466466642509409591999990199110259109059966641999910944099909090266666659065999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p521 : Checked t180 131072 :=
  ⟨blockTape _ _ 28 0x40990264242642409999990242664240999019902402409666599990241999091999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p522 : Checked t180 131071 :=
  ⟨blockSplit (L:=131071) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p520.exclusion) p521.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p523 : Checked t180 120158 :=
  ⟨blockJump (M:=131071) (by decide +kernel) p522.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p524 : Checked t181 154724 :=
  ⟨blockTape _ _ 28 0x10019999445019909191999094666442424999990909111090259999666419424251990599991425999025909442642499999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p525 : Checked t182 194912 :=
  ⟨blockTape _ _ 43 0x10026640266665090906640964251666440990909909090666659906510259966664099109026599902642426419064442509059965999996666409902409666642440665990066590109999440999442426591100266665909424424265994666590066596666406642419906466599909440991066664099090666419191999999090259094599911064666642542510902599941919096666664066424199064665999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p526 : Checked t183 194912 :=
  ⟨blockTape _ _ 31 0x42502640264266664026409999090902640902666664242409999999090264424066666424402665999902642590259064090999026419199990650945906666640199940965009966664190909906441999990264191991164666666409909641642441999065990650901666599065066664191019991991419999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p527 : Checked t183 194911 :=
  ⟨blockSplit (L:=194911) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p525.exclusion) p526.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p528 : Checked t183 154724 :=
  ⟨blockJump (M:=194911) (by decide +kernel) p527.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p529 : Checked t183 154723 :=
  ⟨blockSplit (L:=154723) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p524.exclusion) p528.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p530 : Checked t183 149504 :=
  ⟨blockJump (M:=154723) (by decide +kernel) p529.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p531 : Checked t184 154724 :=
  ⟨blockTape _ _ 43 0x40909990900666640266402590650265091909666666405909441996664196666402665024096664250900999659990264240099966409640241999942440999941909090599990906644409666466402596599102599026566666442502641991026640666666509106664240099640994191111999966599199094642402596659999990909094256664090909995966442502642644099902666665999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p532 : Checked t185 154724 :=
  ⟨blockTape _ _ 45 0x10902649909099090266409902666664242419909099990264009999900999090264190941099906424266424199064019996665094242659096666666642409909110911990199666666409640659102591102642409999996441990906642409666409640994240999664250909964241994509102659964240265996666665999999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p533 : Checked t185 154723 :=
  ⟨blockSplit (L:=154723) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p531.exclusion) p532.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p534 : Checked t185 149504 :=
  ⟨blockJump (M:=154723) (by decide +kernel) p533.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p535 : Checked t185 149503 :=
  ⟨blockSplit (L:=149503) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p530.exclusion) p534.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p536 : Checked t185 131072 :=
  ⟨blockJump (M:=149503) (by decide +kernel) p535.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p537 : Checked t186 131072 :=
  ⟨blockTape _ _ 31 0x10099902640902666664024099999026409909066419042666666664099026424264240999999024266424099902641026666410666424066416666666640266424199064026664026644499999909409901919999009906424106466666664099064644666641999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p538 : Checked t186 131071 :=
  ⟨blockSplit (L:=131071) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p536.exclusion) p537.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p539 : Checked t186 120158 :=
  ⟨blockJump (M:=131071) (by decide +kernel) p538.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p540 : Checked t186 120157 :=
  ⟨blockSplit (L:=120157) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p523.exclusion) p539.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p541 : Checked t186 63488 :=
  ⟨blockJump (M:=120157) (by decide +kernel) p540.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p542 : Checked t186 63487 :=
  ⟨blockSplit (L:=63487) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p519.exclusion) p541.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p543 : Checked t186 8192 :=
  ⟨blockJump (M:=63487) (by decide +kernel) p542.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p544 : Checked t187 8192 :=
  ⟨blockTape _ _ 17 0x42456402665026419025999659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p545 : Checked t187 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p543.exclusion) p544.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p546 : Checked t187 6092 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p545.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p547 : Checked t188 6092 :=
  ⟨blockTape _ _ 27 0x109244264096642509590099902409999094026640590966666650249942644651066409664259999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p548 : Checked t188 6091 :=
  ⟨blockSplit (L:=6091) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p546.exclusion) p547.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p549 : Checked t188 5828 :=
  ⟨blockJump (M:=6091) (by decide +kernel) p548.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p550 : Checked t188 5827 :=
  ⟨blockSplit (L:=5827) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p518.exclusion) p549.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p551 : Checked t188 3968 :=
  ⟨blockJump (M:=5827) (by decide +kernel) p550.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p552 : Checked t188 3967 :=
  ⟨blockSplit (L:=3967) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p517.exclusion) p551.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p553 : Checked t188 1524 :=
  ⟨blockJump (M:=3967) (by decide +kernel) p552.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p554 : Checked t189 1524 :=
  ⟨blockTape _ _ 21 0x409264264099099909026664242640999902490999090909924099999024990902641990199999902499090909906666665 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p555 : Checked t189 1523 :=
  ⟨blockSplit (L:=1523) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p553.exclusion) p554.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p556 : Checked t189 1488 :=
  ⟨blockJump (M:=1523) (by decide +kernel) p555.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p557 : Checked t189 1487 :=
  ⟨blockSplit (L:=1487) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p516.exclusion) p556.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p558 : Checked t189 824 :=
  ⟨blockJump (M:=1487) (by decide +kernel) p557.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p559 : Checked t190 824 :=
  ⟨blockTape _ _ 35 0x42494240999649026424266409994026426642424241999090259999909240990900665999059095999026409599002665642424066665644066640099990242664250264109999999959142424199966666599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p560 : Checked t190 823 :=
  ⟨blockSplit (L:=823) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p558.exclusion) p559.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p561 : Checked t190 762 :=
  ⟨blockJump (M:=823) (by decide +kernel) p560.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p562 : Checked t190 761 :=
  ⟨blockSplit (L:=761) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p515.exclusion) p561.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p563 : Checked t190 752 :=
  ⟨blockJump (M:=761) (by decide +kernel) p562.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p564 : Checked t190 751 :=
  ⟨blockSplit (L:=751) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p514.exclusion) p563.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p565 : Checked t190 744 :=
  ⟨blockJump (M:=751) (by decide +kernel) p564.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p566 : Checked t190 743 :=
  ⟨blockSplit (L:=743) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p250.exclusion) p565.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p567 : Checked t190 618 :=
  ⟨blockJump (M:=743) (by decide +kernel) p566.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p568 : Checked t190 617 :=
  ⟨blockSplit (L:=617) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p249.exclusion) p567.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p569 : Checked t190 564 :=
  ⟨blockJump (M:=617) (by decide +kernel) p568.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p570 : Checked t190 563 :=
  ⟨blockSplit (L:=563) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p215.exclusion) p569.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p571 : Checked t190 128 :=
  ⟨blockJump (M:=563) (by decide +kernel) p570.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p572 : Checked t191 128 :=
  ⟨blockTape _ _ 15 0x424099909642402566659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p573 : Checked t191 127 :=
  ⟨blockSplit (L:=127) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p571.exclusion) p572.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p574 : Checked t191 104 :=
  ⟨blockJump (M:=127) (by decide +kernel) p573.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p575 : Checked t192 104 :=
  ⟨blockTape _ _ 12 0x10924249242599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p576 : Checked t192 103 :=
  ⟨blockSplit (L:=103) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p574.exclusion) p575.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p577 : Checked t192 74 :=
  ⟨blockJump (M:=103) (by decide +kernel) p576.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p578 : Checked t193 74 :=
  ⟨blockTape _ _ 14 0x10249264249092491999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p579 : Checked t193 73 :=
  ⟨blockSplit (L:=73) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p577.exclusion) p578.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p580 : Checked t193 62 :=
  ⟨blockJump (M:=73) (by decide +kernel) p579.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p581 : Checked t193 61 :=
  ⟨blockSplit (L:=61) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p187.exclusion) p580.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p582 : Checked t193 48 :=
  ⟨blockJump (M:=61) (by decide +kernel) p581.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p583 : Checked t194 104 :=
  ⟨blockTape _ _ 33 0x1095090990909990909909009959026599909109094116666664502642426424099999019025919990096642502641926599926666419019959090264409909099999964099024266641940266444419964240966599990099026419094666665025999966659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p584 : Checked t195 104 :=
  ⟨blockTape _ _ 51 0x10650925090924099990266509099090640999902640259990464099066664259990264509664254441990646666666590906642409902510466666664066406506500999199999142502659009991024026599902590099942419409666409642509666644409659911666664196665990499999025024266402640990909466666502599999095119990099009990264246666650265999964249190925942499999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p585 : Checked t195 103 :=
  ⟨blockSplit (L:=103) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p583.exclusion) p584.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p586 : Checked t195 74 :=
  ⟨blockJump (M:=103) (by decide +kernel) p585.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p587 : Checked t196 74 :=
  ⟨blockTape _ _ 16 0x41909424096424959999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p588 : Checked t196 73 :=
  ⟨blockSplit (L:=73) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p586.exclusion) p587.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p589 : Checked t196 72 :=
  ⟨blockJump (M:=73) (by decide +kernel) p588.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p590 : Checked t197 74168 :=
  ⟨blockTape _ _ 8 0x40665 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p591 : Checked t198 223088 :=
  ⟨blockTape _ _ 35 0x1019424099025999090902599902642502642426642424990909909099099999090990906664240999110666419999064649999909424096641941999999040990642509664250664199999659999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p592 : Checked t199 262112 :=
  ⟨blockTape _ _ 44 0x10642590902640999909090999099090640999990909909099091266642426424499909242642491909199905906644249091919942666666424199124019965900999424090259991096510994191664251640994419666666659025944666664490596425109099659090659025999999996409909242590909909099091266642419944905964099416590659999996444264242659659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p593 : Checked t200 499712 :=
  ⟨blockTape _ _ 28 0x11090264509019996419066409664666642506401664096599911424199666442426424199906442496642519199966666441940664099100996425094259666665999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p594 : Checked t201 569984 :=
  ⟨blockTape _ _ 4 0x45 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p595 : Checked t202 776222 :=
  ⟨blockTape _ _ 31 0x4424099990099902640990906666640990909199909091991066441966409659990259019651425111665964251990599990666665 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p596 : Checked t203 2096894 :=
  ⟨blockTape _ _ 35 0x4099090259902590940902665902591066459999999026424266424246642464666402419996419109664249424909099925909099099424264242664190259906466640965094246666599964242640964251096466665990900990242426666665990264199064640965999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p597 : Checked t204 2096894 :=
  ⟨blockTape _ _ 30 0x1002666410999026424096640964250256425666666409909090266664242426642426424646664240265664002666659096664099090999090919909191999025902649424264099090999910966596442426599900266659999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p598 : Checked t204 2096893 :=
  ⟨blockSplit (L:=2096893) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p596.exclusion) p597.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p599 : Checked t204 1048448 :=
  ⟨blockJump (M:=2096893) (by decide +kernel) p598.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p600 : Checked t205 1048448 :=
  ⟨blockTape _ _ 34 0x409940266409909090259999025909424265909006656650659990264242665009964240999242424099990909909099990942596659090265096666402419999666659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p601 : Checked t205 1048447 :=
  ⟨blockSplit (L:=1048447) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p599.exclusion) p600.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p602 : Checked t205 776222 :=
  ⟨blockJump (M:=1048447) (by decide +kernel) p601.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p603 : Checked t205 776221 :=
  ⟨blockSplit (L:=776221) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p595.exclusion) p602.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p604 : Checked t205 569984 :=
  ⟨blockJump (M:=776221) (by decide +kernel) p603.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p605 : Checked t205 569983 :=
  ⟨blockSplit (L:=569983) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p594.exclusion) p604.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p606 : Checked t205 524288 :=
  ⟨blockJump (M:=569983) (by decide +kernel) p605.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p607 : Checked t206 524288 :=
  ⟨blockTape _ _ 18 0x41900966640026664096424666642599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p608 : Checked t206 524287 :=
  ⟨blockSplit (L:=524287) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p606.exclusion) p607.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p609 : Checked t206 499712 :=
  ⟨blockJump (M:=524287) (by decide +kernel) p608.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p610 : Checked t206 499711 :=
  ⟨blockSplit (L:=499711) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p593.exclusion) p609.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p611 : Checked t206 388112 :=
  ⟨blockJump (M:=499711) (by decide +kernel) p610.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p612 : Checked t207 388112 :=
  ⟨blockTape _ _ 33 0x42406642440659999090909446511999999901990640964424264242659650924242640266664246424909099909099999026419994099099026419906499914259164251999091640666425919990650664164249466642599999109440266640990242642426656446466666642426510099990264090995909666419999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p613 : Checked t207 388111 :=
  ⟨blockSplit (L:=388111) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p611.exclusion) p612.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p614 : Checked t207 262112 :=
  ⟨blockJump (M:=388111) (by decide +kernel) p613.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p615 : Checked t207 262111 :=
  ⟨blockSplit (L:=262111) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p592.exclusion) p614.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p616 : Checked t207 223088 :=
  ⟨blockJump (M:=262111) (by decide +kernel) p615.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p617 : Checked t207 223087 :=
  ⟨blockSplit (L:=223087) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p591.exclusion) p616.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p618 : Checked t207 131072 :=
  ⟨blockJump (M:=223087) (by decide +kernel) p617.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p619 : Checked t208 149504 :=
  ⟨blockTape _ _ 30 0x106400999990909019901910266664026651466666402656402665026509019996666640990664102666599900656646464064026666599142599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p620 : Checked t209 223088 :=
  ⟨blockTape _ _ 20 0x402664409964025990909666419406590942566642425999909199 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p621 : Checked t210 262112 :=
  ⟨blockTape _ _ 40 0x42425909142426542419900999199025909991099109244664259199919910991092441999426664666664259025999090964664246640266510265999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p622 : Checked t211 262112 :=
  ⟨blockTape _ _ 44 0x109026402666424240999999090909106666409909066446666664026640266424164999901990900066666640266424402599911466419199999140996666424509019996642500999026506509025091059996640990909066665996450199009999659999090199902566666450099990926419099902599990240266664240259999009994646409659999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p623 : Checked t211 262111 :=
  ⟨blockSplit (L:=262111) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p621.exclusion) p622.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p624 : Checked t211 223088 :=
  ⟨blockJump (M:=262111) (by decide +kernel) p623.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p625 : Checked t211 223087 :=
  ⟨blockSplit (L:=223087) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p620.exclusion) p624.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p626 : Checked t211 157952 :=
  ⟨blockJump (M:=223087) (by decide +kernel) p625.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p627 : Checked t212 157952 :=
  ⟨blockTape _ _ 25 0x1090990264199902640999090266641026664240990196466664026644009996425666666424264240666406649999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p628 : Checked t212 157951 :=
  ⟨blockSplit (L:=157951) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p626.exclusion) p627.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p629 : Checked t212 149504 :=
  ⟨blockJump (M:=157951) (by decide +kernel) p628.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p630 : Checked t212 149503 :=
  ⟨blockSplit (L:=149503) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p619.exclusion) p629.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p631 : Checked t212 131072 :=
  ⟨blockJump (M:=149503) (by decide +kernel) p630.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p632 : Checked t212 131071 :=
  ⟨blockSplit (L:=131071) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p618.exclusion) p631.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p633 : Checked t212 74168 :=
  ⟨blockJump (M:=131071) (by decide +kernel) p632.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p634 : Checked t212 74167 :=
  ⟨blockSplit (L:=74167) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p590.exclusion) p633.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p635 : Checked t212 8192 :=
  ⟨blockJump (M:=74167) (by decide +kernel) p634.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p636 : Checked t213 8192 :=
  ⟨blockTape _ _ 18 0x10906646424466409665026445990264059999990900909996659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p637 : Checked t213 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p635.exclusion) p636.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p638 : Checked t213 618 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p637.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p639 : Checked t214 762 :=
  ⟨blockTape _ _ 15 0x109026409901666665 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p640 : Checked t215 36672 :=
  ⟨blockTape _ _ 6 0x1065 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p641 : Checked t216 39504 :=
  ⟨blockTape _ _ 16 0x109046590906666409024966659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p642 : Checked t217 48768 :=
  ⟨blockTape _ _ 26 0x409942424099901992665900990264999910266590242659150924264242502659642425999109999906599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p643 : Checked t218 74168 :=
  ⟨blockTape _ _ 48 0x1092490264264266424909242642646640910666664066642492464249026464165991009966642490924994640995024265002599900966419665909102659901964259199026510666640994066666664099090999409642519909666642424099506499991999090244242426641901999099999996409099659009909026466659990644996419999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p644 : Checked t219 74168 :=
  ⟨blockTape _ _ 26 0x10264099909909242426499099909099240990990266642490264666409640966642424990266409990909249909090990264199999090190199999990940665999909090999099090926402649990924249264242642424990990924249905999999094025999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p645 : Checked t219 74167 :=
  ⟨blockSplit (L:=74167) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p643.exclusion) p644.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p646 : Checked t219 48768 :=
  ⟨blockJump (M:=74167) (by decide +kernel) p645.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p647 : Checked t219 48767 :=
  ⟨blockSplit (L:=48767) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p642.exclusion) p646.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p648 : Checked t219 39504 :=
  ⟨blockJump (M:=48767) (by decide +kernel) p647.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p649 : Checked t219 39503 :=
  ⟨blockSplit (L:=39503) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p641.exclusion) p648.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p650 : Checked t219 36672 :=
  ⟨blockJump (M:=39503) (by decide +kernel) p649.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p651 : Checked t219 36671 :=
  ⟨blockSplit (L:=36671) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p640.exclusion) p650.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p652 : Checked t219 1952 :=
  ⟨blockJump (M:=36671) (by decide +kernel) p651.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p653 : Checked t220 2928 :=
  ⟨blockTape _ _ 37 0x10916424909246650090999942440666424266644199666409924240666590249909090199902642441096425999999990240659996424096650924246424664099990924242466590664426664256666424026665091424926666425064099912419999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p654 : Checked t221 2928 :=
  ⟨blockTape _ _ 56 0x109090926419909092640999990264190264099990266409906450265019909066409901990099906444424502642426659966666664244196642506599999659990256425999990264244266426424254026650900999906424090199994409659999965990959999026424096409666402656640964240265994096664009999009990066650099064440959999990265009966666659999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p655 : Checked t221 2927 :=
  ⟨blockSplit (L:=2927) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p653.exclusion) p654.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p656 : Checked t221 1952 :=
  ⟨blockJump (M:=2927) (by decide +kernel) p655.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p657 : Checked t221 1951 :=
  ⟨blockSplit (L:=1951) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p652.exclusion) p656.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p658 : Checked t221 824 :=
  ⟨blockJump (M:=1951) (by decide +kernel) p657.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p659 : Checked t222 824 :=
  ⟨blockTape _ _ 23 0x109240992426590265024099990264240999090256641642566666599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p660 : Checked t222 823 :=
  ⟨blockSplit (L:=823) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p658.exclusion) p659.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p661 : Checked t222 762 :=
  ⟨blockJump (M:=823) (by decide +kernel) p660.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p662 : Checked t222 761 :=
  ⟨blockSplit (L:=761) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p639.exclusion) p661.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p663 : Checked t222 618 :=
  ⟨blockJump (M:=761) (by decide +kernel) p662.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p664 : Checked t222 617 :=
  ⟨blockSplit (L:=617) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p638.exclusion) p663.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p665 : Checked t222 192 :=
  ⟨blockJump (M:=617) (by decide +kernel) p664.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p666 : Checked t223 618 :=
  ⟨blockTape _ _ 41 0x42424266509099091159914195909026642426659909511902640199664246409902665009990905909666590909966424919026564519244909964249666640199909009990906466666599909064256666642540996406641642514240665106666509090966509666666400999640919999999090909990099990909910266440266599900996409966659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p667 : Checked t224 762 :=
  ⟨blockTape _ _ 30 0x4254240999090599025909424240966650944099664096599999042596425096590941965999424264249066409909666599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p668 : Checked t225 1524 :=
  ⟨blockTape _ _ 29 0x1024099990264164254026640999026424409966642450199666659902656665 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p669 : Checked t226 8192 :=
  ⟨blockTape _ _ 37 0x40992424264464242650966640099026646599990642599091990066599025991249464259064199909249242490999090256664026492640999440990990909910999996419019996402659064599990946642491190959964092590259909942442664164646666424925242426425909642596419666649 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p670 : Checked t227 8192 :=
  ⟨blockTape _ _ 35 0x109249242590924196642490926424266424265909099909642514246466640665026545119909090990259991425066664251990259066425091999199916666642490902664240999909090099999990026644999966424924249092499099009996642599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p671 : Checked t227 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p669.exclusion) p670.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p672 : Checked t227 3062 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p671.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p673 : Checked t228 9344 :=
  ⟨blockTape _ _ 40 0x1009990640990906666644264241990199009945090996599999009991025909409942419040994409664425906666666644099446664419909409909099964099090999442496466665999999902515025642426424266542599999166665 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p674 : Checked t229 15584 :=
  ⟨blockTape _ _ 47 0x4242640990066666500999009906440266664066424244096666642424440265942426424065999409659999991090665906666666640902642424099999990944099906441999096642441999040905666659999901990909100965090665999999664019990640905999906524664099425906640900665642599999909099664099090910199999909059900966440995999199019900965991666640266419096659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p675 : Checked t230 15584 :=
  ⟨blockTape _ _ 41 0x425096424902642665026424114499999900099994240666409906450264191026509099641919999966641914240995999095999664096425090099665991009965909409909006424266599996591441026596666659999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p676 : Checked t230 15583 :=
  ⟨blockSplit (L:=15583) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p674.exclusion) p675.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p677 : Checked t230 9344 :=
  ⟨blockJump (M:=15583) (by decide +kernel) p676.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p678 : Checked t230 9343 :=
  ⟨blockSplit (L:=9343) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p673.exclusion) p677.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p679 : Checked t230 8192 :=
  ⟨blockJump (M:=9343) (by decide +kernel) p678.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p680 : Checked t231 8192 :=
  ⟨blockTape _ _ 9 0x409902599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p681 : Checked t231 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p679.exclusion) p680.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p682 : Checked t231 4938 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p681.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p683 : Checked t232 8192 :=
  ⟨blockTape _ _ 42 0x4026590940965990906499424264264099099059996424264096440640990905909502642446665999999666509666424264026644424199999940264026666509090199910664666425019990910666442424266440659996666640266442466641642644199999106641909424909409966424259102665019949999409909092664242642424249909066664241916664250499990659905966466666425190656406640999102666599999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p684 : Checked t233 8192 :=
  ⟨blockTape _ _ 6 0x42459 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p685 : Checked t233 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p683.exclusion) p684.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p686 : Checked t233 5844 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p685.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p687 : Checked t234 9344 :=
  ⟨blockTape _ _ 49 0x11096409909424099999026504199909106640990641910944191119990646642450902665991424099966466599091099909026642409999090266409909099990264242664242641911999999966666666641909090902599990199090259911026566445666666509444599902651091109642599996644424109642599996666659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p688 : Checked t235 16382 :=
  ⟨blockTape _ _ 24 0x102642640999064504242666599102409902599996640996642425096506494259999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p689 : Checked t236 16382 :=
  ⟨blockTape _ _ 31 0x42426424264264099099009999990940266590909091026666406642401999909009999006664066424246666666665094240199996419009999102664164096459999090919911991425424265666644099642590599109099599990066640266419064599994096491910902665666664099019906449990264466446666440999064199909664425901925999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p690 : Checked t236 16381 :=
  ⟨blockSplit (L:=16381) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p688.exclusion) p689.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p691 : Checked t236 15584 :=
  ⟨blockJump (M:=16381) (by decide +kernel) p690.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p692 : Checked t237 15584 :=
  ⟨blockTape _ _ 34 0x402664099909099092490909909999109642510642401999999642500999026406642444591999999640990902599025902659991091026665909019994250909944259664249459999064240659996644419965999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p693 : Checked t237 15583 :=
  ⟨blockSplit (L:=15583) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p691.exclusion) p692.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p694 : Checked t237 9344 :=
  ⟨blockJump (M:=15583) (by decide +kernel) p693.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p695 : Checked t237 9343 :=
  ⟨blockSplit (L:=9343) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p687.exclusion) p694.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p696 : Checked t237 8192 :=
  ⟨blockJump (M:=9343) (by decide +kernel) p695.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p697 : Checked t238 8192 :=
  ⟨blockTape _ _ 10 0x1090664409999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p698 : Checked t238 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p696.exclusion) p697.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p699 : Checked t238 6144 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p698.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p700 : Checked t239 6144 :=
  ⟨blockTape _ _ 22 0x42426409990924909242649909242649092490926426664249242492499092490264264264509659026599999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p701 : Checked t239 6143 :=
  ⟨blockSplit (L:=6143) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p699.exclusion) p700.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p702 : Checked t239 5844 :=
  ⟨blockJump (M:=6143) (by decide +kernel) p701.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p703 : Checked t239 5843 :=
  ⟨blockSplit (L:=5843) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p686.exclusion) p702.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p704 : Checked t239 4938 :=
  ⟨blockJump (M:=5843) (by decide +kernel) p703.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p705 : Checked t239 4937 :=
  ⟨blockSplit (L:=4937) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p682.exclusion) p704.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p706 : Checked t239 3062 :=
  ⟨blockJump (M:=4937) (by decide +kernel) p705.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p707 : Checked t239 3061 :=
  ⟨blockSplit (L:=3061) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p672.exclusion) p706.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p708 : Checked t239 1532 :=
  ⟨blockJump (M:=3061) (by decide +kernel) p707.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p709 : Checked t240 1532 :=
  ⟨blockTape _ _ 13 0x424264642650909066659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p710 : Checked t240 1531 :=
  ⟨blockSplit (L:=1531) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p708.exclusion) p709.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p711 : Checked t240 1524 :=
  ⟨blockJump (M:=1531) (by decide +kernel) p710.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p712 : Checked t240 1523 :=
  ⟨blockSplit (L:=1523) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p668.exclusion) p711.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p713 : Checked t240 824 :=
  ⟨blockJump (M:=1523) (by decide +kernel) p712.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p714 : Checked t241 9344 :=
  ⟨blockTape _ _ 34 0x41642550941910910910199996666425009942419265966409402665966666642564244266409909009990266666540266402599064265909026650924264242425094099199999096642424265666664999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p715 : Checked t242 97928 :=
  ⟨blockTape _ _ 17 0x4190264066650909425419666599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p716 : Checked t243 131072 :=
  ⟨blockTape _ _ 37 0x409019999091109026659664250259425094242650264419094259999999990650646459999059424426651066425424924419906641999094259096425912599109066651999919990264242409999945109009999666641910664191666424646666644096591194190659999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p717 : Checked t244 131072 :=
  ⟨blockTape _ _ 28 0x42400999990640266644242450642419966666409641909410265966666664090909026666641902401965999910256640902665909090999664424099965999094591999026424419990264191066664164259066666406446664424666419199905909999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p718 : Checked t244 131071 :=
  ⟨blockSplit (L:=131071) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p716.exclusion) p717.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p719 : Checked t244 97928 :=
  ⟨blockJump (M:=131071) (by decide +kernel) p718.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p720 : Checked t244 97927 :=
  ⟨blockSplit (L:=97927) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p715.exclusion) p719.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p721 : Checked t244 15584 :=
  ⟨blockJump (M:=97927) (by decide +kernel) p720.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p722 : Checked t245 15584 :=
  ⟨blockTape _ _ 44 0x409951099009990026666656440999090266409909019666664240199994454664666419106402665090649909142419966641919090906665664240964099424099966590264099942409996424264240664999109909019919999442499246466666666641109026659640994099441990666419999900996599059640266509066425666640991999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p723 : Checked t245 15583 :=
  ⟨blockSplit (L:=15583) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p721.exclusion) p722.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p724 : Checked t245 13184 :=
  ⟨blockJump (M:=15583) (by decide +kernel) p723.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p725 : Checked t246 97928 :=
  ⟨blockTape _ _ 43 0x1091909425906599094026659009996641940910099966659016402596510990924419999090900965999942500999094250909099965996425909090259990099959915106424250941659991066666664099244096664099109026426666590659999999009991025659090902666424199026424910666666590901999091066642442510599916664666599906599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p726 : Checked t247 97928 :=
  ⟨blockTape _ _ 39 0x1024990099902642402666666402664099910664240199999090240999999901990264240664250900999964244416596641911665999999026424409664244259941942424990909900999019666659090266406664426424240965999064666441990644096659910196641999106599966666424096659999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p727 : Checked t247 97927 :=
  ⟨blockSplit (L:=97927) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p725.exclusion) p726.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p728 : Checked t247 76761 :=
  ⟨blockJump (M:=97927) (by decide +kernel) p727.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p729 : Checked t247 16382 :=
  ⟨blockJump (M:=76761) (by decide +kernel) p728.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p730 : Checked t248 16382 :=
  ⟨blockTape _ _ 14 0x10950900999959 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p731 : Checked t248 16381 :=
  ⟨blockSplit (L:=16381) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p729.exclusion) p730.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p732 : Checked t248 15584 :=
  ⟨blockJump (M:=16381) (by decide +kernel) p731.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p733 : Checked t249 15584 :=
  ⟨blockTape _ _ 13 0x42425424199599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p734 : Checked t249 15583 :=
  ⟨blockSplit (L:=15583) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p732.exclusion) p733.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p735 : Checked t249 13184 :=
  ⟨blockJump (M:=15583) (by decide +kernel) p734.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p736 : Checked t249 13183 :=
  ⟨blockSplit (L:=13183) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p724.exclusion) p735.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p737 : Checked t249 12242 :=
  ⟨blockJump (M:=13183) (by decide +kernel) p736.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p738 : Checked t250 12242 :=
  ⟨blockTape _ _ 19 0x10264240910259995999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p739 : Checked t250 12241 :=
  ⟨blockSplit (L:=12241) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p737.exclusion) p738.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p740 : Checked t250 9344 :=
  ⟨blockJump (M:=12241) (by decide +kernel) p739.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p741 : Checked t250 9343 :=
  ⟨blockSplit (L:=9343) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p714.exclusion) p740.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p742 : Checked t250 8192 :=
  ⟨blockJump (M:=9343) (by decide +kernel) p741.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p743 : Checked t251 8192 :=
  ⟨blockTape _ _ 25 0x10240999902640664164009966419094064166666659999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p744 : Checked t251 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p742.exclusion) p743.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p745 : Checked t251 6122 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p744.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p746 : Checked t252 6122 :=
  ⟨blockTape _ _ 12 0x109026424099999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p747 : Checked t252 6121 :=
  ⟨blockSplit (L:=6121) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p745.exclusion) p746.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p748 : Checked t252 6092 :=
  ⟨blockJump (M:=6121) (by decide +kernel) p747.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p749 : Checked t253 6092 :=
  ⟨blockTape _ _ 30 0x1009990026664190264240999990902664190902566642442566450659064419091096666659999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p750 : Checked t253 6091 :=
  ⟨blockSplit (L:=6091) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p748.exclusion) p749.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p751 : Checked t253 3062 :=
  ⟨blockJump (M:=6091) (by decide +kernel) p750.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p752 : Checked t254 3062 :=
  ⟨blockTape _ _ 6 0x109099 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p753 : Checked t254 3061 :=
  ⟨blockSplit (L:=3061) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p751.exclusion) p752.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p754 : Checked t254 1532 :=
  ⟨blockJump (M:=3061) (by decide +kernel) p753.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p755 : Checked t255 1532 :=
  ⟨blockTape _ _ 2 0x4 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p756 : Checked t255 1531 :=
  ⟨blockSplit (L:=1531) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p754.exclusion) p755.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p757 : Checked t255 1524 :=
  ⟨blockJump (M:=1531) (by decide +kernel) p756.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p758 : Checked t256 1524 :=
  ⟨blockTape _ _ 18 0x4242490264240999902664099999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p759 : Checked t256 1523 :=
  ⟨blockSplit (L:=1523) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p757.exclusion) p758.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p760 : Checked t256 824 :=
  ⟨blockJump (M:=1523) (by decide +kernel) p759.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p761 : Checked t256 823 :=
  ⟨blockSplit (L:=823) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p713.exclusion) p760.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p762 : Checked t256 762 :=
  ⟨blockJump (M:=823) (by decide +kernel) p761.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p763 : Checked t256 761 :=
  ⟨blockSplit (L:=761) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p667.exclusion) p762.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p764 : Checked t256 618 :=
  ⟨blockJump (M:=761) (by decide +kernel) p763.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p765 : Checked t256 617 :=
  ⟨blockSplit (L:=617) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p666.exclusion) p764.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p766 : Checked t256 488 :=
  ⟨blockJump (M:=617) (by decide +kernel) p765.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p767 : Checked t257 488 :=
  ⟨blockTape _ _ 46 0x424242402649999000990900266666666664099090026664099424099064666424095909099026419995090996664094099024099999659909506424509440996590909942496666424650906644242642426650916459999109909659999910259266666666640009999900999026424026409999902642424099090909999909026424254099409026501996659090265009965996666666666666659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p768 : Checked t257 487 :=
  ⟨blockSplit (L:=487) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p766.exclusion) p767.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p769 : Checked t257 384 :=
  ⟨blockJump (M:=487) (by decide +kernel) p768.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p770 : Checked t258 384 :=
  ⟨blockTape _ _ 14 0x4242499242642426426424999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p771 : Checked t258 383 :=
  ⟨blockSplit (L:=383) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p769.exclusion) p770.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p772 : Checked t258 192 :=
  ⟨blockJump (M:=383) (by decide +kernel) p771.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p773 : Checked t258 191 :=
  ⟨blockSplit (L:=191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p665.exclusion) p772.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p774 : Checked t258 128 :=
  ⟨blockJump (M:=191) (by decide +kernel) p773.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p775 : Checked t259 128 :=
  ⟨blockTape _ _ 9 0x10901999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p776 : Checked t259 127 :=
  ⟨blockSplit (L:=127) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p774.exclusion) p775.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p777 : Checked t259 104 :=
  ⟨blockJump (M:=127) (by decide +kernel) p776.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p778 : Checked t260 104 :=
  ⟨blockTape _ _ 12 0x424909192424999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p779 : Checked t260 103 :=
  ⟨blockSplit (L:=103) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p777.exclusion) p778.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p780 : Checked t260 74 :=
  ⟨blockJump (M:=103) (by decide +kernel) p779.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p781 : Checked t261 74 :=
  ⟨blockTape _ _ 12 0x109092642424249999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p782 : Checked t261 73 :=
  ⟨blockSplit (L:=73) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p780.exclusion) p781.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p783 : Checked t261 72 :=
  ⟨blockJump (M:=73) (by decide +kernel) p782.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p784 : Checked t261 71 :=
  ⟨blockSplit (L:=71) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p589.exclusion) p783.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p785 : Checked t261 62 :=
  ⟨blockJump (M:=71) (by decide +kernel) p784.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p786 : Checked t262 62 :=
  ⟨blockTape _ _ 14 0x109066409902666424264240659999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p787 : Checked t262 61 :=
  ⟨blockSplit (L:=61) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p785.exclusion) p786.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p788 : Checked t262 48 :=
  ⟨blockJump (M:=61) (by decide +kernel) p787.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p789 : Checked t262 47 :=
  ⟨blockSplit (L:=47) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p582.exclusion) p788.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p790 : Checked t262 38 :=
  ⟨blockJump (M:=47) (by decide +kernel) p789.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p791 : Checked t263 38 :=
  ⟨blockTape _ _ 20 0x424249909909242426642426664249092640909990990919092490924999099999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p792 : Checked t263 37 :=
  ⟨blockSplit (L:=37) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p790.exclusion) p791.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p793 : Checked t263 32 :=
  ⟨blockJump (M:=37) (by decide +kernel) p792.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
theorem certified : Block o (s OneRouting.base [11]) 32 := p793.exclusion

end Search243.OneLock.FirstNoEleven

end

section

/- Fixed-eleven child of the unit-charge cofactor split. Restore the numerical
window before applying the two certificates for the possible prime sets below 32. -/

namespace OMA.UnitFixedEleven
open Finset Search243 Search243.OneLock Search243.LockCheck

private abbrev core : Finset ℕ := {5,7,11,13,19,31}

private theorem base_mem (p : ℕ) : p ∈ OneRouting.base ↔ p ∈ core := by
  simp only [OneRouting.base, core, List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton]
  tauto

private theorem with17_mem (p : ℕ) : p ∈ OneRouting.with17 ↔ p ∈ core ∨ p=17 := by
  simp only [OneRouting.with17, core, List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton]
  tauto

private theorem core_small (p : ℕ) (hp : p∈core) : p<32 := by
  simp only [core,mem_insert,mem_singleton] at hp
  omega

private theorem exclude_prefix {Q : Finset ℕ} {X : List ℕ}
    (res : Family.Support (2^90) Q {11}) (px : Prefix Q X 32)
    (sorted : X.Pairwise (· > ·))
    (block : Block (fastOps ElevenScreen.reject (2^90) 1) (OneCache.fromPrefix X [11]) 32) : False := by
  have accepted (p : ℕ) (hp : p ∈ Q) : ElevenScreen.reject p=false := by
    obtain ⟨pr,_,ex⟩ := res.allowed p hp
    simp only [mem_insert,mem_singleton,not_or] at ex
    exact ElevenScreen.reject_false pr ex.1 ex.2.1 ex.2.2
  have rules := validOfAgrees res (show (11+1).factorization 3 = 1 by decide +kernel)
    accepted (fast_agrees ElevenScreen.reject (2^90) 1)
  have pz : Prefix ({11}:Finset ℕ) [11] 32 := by
    refine ⟨by decide,fun p => ?_⟩
    simp <;> omega
  exact block 11 Q _ rules ⟨by decide,X,[11],rfl,px,pz,sorted⟩

theorem fixed_eleven :
    ∀ (V : Finset ℕ) (N : ℕ),
    (∀p∈V,p.Prime ∧ (p=17 ∨ 32≤p) ∧ p∉({137,547}:Finset ℕ)) →
    (∏p∈V,(p+1)) ∣ 2^N*9*7657*(∏p∈V,p) →
    (2274129/2097152:ℚ)*((2^90:ℚ)/(2^90+1)) ≤ (∏p∈V,(((p:ℚ)+1)/p)) →
    (∏p∈V,(((p:ℚ)+1)/p)) < (2274129/2097152:ℚ) → False := by
  apply OMA.UnitStrip.back_eleven
  intro Q N head lower allowed h11 div lo hi
  have support : Family.Support (2^90) Q {11} :=
    OMA.CompositeOneNumerical.support_of_divides allowed h11 (by decide) div lo hi
  have small (p : ℕ) (hp : p∈Q) (lt : p<32) : p∈core ∨ p=17 := by
    by_cases h : p∈core
    · exact Or.inl h
    · exact Or.inr ((lower p (mem_sdiff.mpr ⟨hp,h⟩)).resolve_right (by omega))
  by_cases have17 : 17∈Q
  · have px : Prefix Q OneRouting.with17 32 := by
      refine ⟨by decide,fun p => ?_⟩
      rw [with17_mem]
      constructor
      · rintro (h|rfl)
        · exact ⟨head h,core_small p h⟩
        · exact ⟨have17,by decide⟩
      · exact fun ⟨hp,lt⟩ => small p hp lt
    exact exclude_prefix support px (by decide) FirstHas17.certified
  · have px : Prefix Q OneRouting.base 32 := by
      refine ⟨by decide,fun p => ?_⟩
      rw [base_mem]
      exact ⟨fun h => ⟨head h,core_small p h⟩,
        fun ⟨hp,lt⟩ => (small p hp lt).resolve_right (fun e => have17 (e ▸ hp))⟩
    exact exclude_prefix support px (by decide) FirstNoEleven.certified

end OMA.UnitFixedEleven

end

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1_H1_R1.H2 := OMA.UnitFixedEleven.fixed_eleven
