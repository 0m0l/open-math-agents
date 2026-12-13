import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1

/-! Odd repeated exponents allow a descent to restart at a supplied prime.
Only an even repeated exponent can end the controlled part of the path.
Credit: @wardethan2000-eng. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H2_R3

/-- Bound charges in one segment of simple vertices, starting at a supplied prime. -/
def H1 : Prop :=
  let admissible := fun (t : Fin 1100221) (n : ℕ) (S : Finset ℕ) =>
    let w := fun (U : Finset ℕ) => ∏ z ∈ U, ((z:ℚ)+1)/((z:ℚ)-2-(U.card:ℚ))
    let good := fun (U : Finset ℕ) => ∀ z ∈ U, 128 ≤ z ∧ U.card+3 ≤ z
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n/2^a) ∧
    (∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2 ∣ n) ∧ good S ∧ w S ≤ 2101/2097 ∧
    4∣a ∧ 3∣n ∧ 5∣n ∧ 7∣n ∧ 19∣n ∧
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
    w N ≤ 2101/2097 → (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3=2) ∧
    ∀ z ∈ N, z%3=2 → Even (n.factorization z)) ∧
    16∣a ∧ a%64≠32 ∧ 31∣n ∧
    (∀ q : ℕ, q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31) ∧
    607∣n ∧ 223∣n ∧ ¬433∣n ∧ ¬991∣n ∧ ¬1213∣n ∧ ¬1783∣n ∧ ¬3967∣n ∧
    (t:ℕ)∈S ∧ S.card≤44
  let suppliedBy := fun (n : ℕ) (S : Finset ℕ) (p : ℕ) => p∈n.primeFactors ∧ p≠2 ∧ p∉S ∧ ∃ q∈S, p∣1+q^n.factorization q
  let L := fun (x : ℕ) => (x+1).primeFactors.sup id
  let d := fun (x : ℕ) => (x+1)/L x
  let charge := fun (x : ℕ) => if 2100≤L x ∧ d (L x)<d x ∧ ordCompl[2] (d x)≠1 then 1 else 0
  let simple := fun (n : ℕ) (S : Finset ℕ) (x y : ℕ) => 2100≤x ∧ x∈n.primeFactors ∧ x∉S ∧ L x=y
  ∀ t : Fin 1100221, ∃ A : ℕ, ∀ n S p r, admissible t n S → suppliedBy n S p →
    Relation.ReflTransGen (simple n S) p r → (r<2100 ∨ r∈S) →
    ∀ g : ℕ → ℕ, (∀ x y, simple n S x y → g x=g y+charge x) → g p≤g r+A

/-- Bound the tail only at the first even repeated exponent, reached from an inlet. -/
def H2 : Prop :=
  let admissible := fun (t : Fin 1100221) (n : ℕ) (S : Finset ℕ) =>
    let w := fun (U : Finset ℕ) => ∏ z ∈ U, ((z:ℚ)+1)/((z:ℚ)-2-(U.card:ℚ))
    let good := fun (U : Finset ℕ) => ∀ z ∈ U, 128 ≤ z ∧ U.card+3 ≤ z
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n/2^a) ∧
    (∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2 ∣ n) ∧ good S ∧ w S ≤ 2101/2097 ∧
    4∣a ∧ 3∣n ∧ 5∣n ∧ 7∣n ∧ 19∣n ∧
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
    w N ≤ 2101/2097 → (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3=2) ∧
    ∀ z ∈ N, z%3=2 → Even (n.factorization z)) ∧
    16∣a ∧ a%64≠32 ∧ 31∣n ∧
    (∀ q : ℕ, q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31) ∧
    607∣n ∧ 223∣n ∧ ¬433∣n ∧ ¬991∣n ∧ ¬1213∣n ∧ ¬1783∣n ∧ ¬3967∣n ∧
    (t:ℕ)∈S ∧ S.card≤44
  let suppliedBy := fun (n : ℕ) (S : Finset ℕ) (p : ℕ) => p∈n.primeFactors ∧ p≠2 ∧ p∉S ∧ ∃ q∈S, p∣1+q^n.factorization q
  let L := fun (x : ℕ) => (x+1).primeFactors.sup id
  let d := fun (x : ℕ) => (x+1)/L x
  let charge := fun (x : ℕ) => if 2100≤L x ∧ d (L x)<d x ∧ ordCompl[2] (d x)≠1 then 1 else 0
  let traversable := fun (n : ℕ) (S : Finset ℕ) (x y : ℕ) => 2100≤x ∧ x∈n.primeFactors ∧ (x∉S ∨ Odd (n.factorization x)) ∧ L x=y
  ∀ t : Fin 1100221, ∃ B : ℕ, ∀ n S p r, admissible t n S → suppliedBy n S p →
    Relation.ReflTransGen (traversable n S) p r → 1100221≤r → r∈S →
    Even (n.factorization r) → ∀ f : ℕ → ℕ, f 2=0 →
    (∀ x, x.Prime → x≠2 → f x=f (L x)+charge x) → f r≤B

lemma parent_spec {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    (((p+1).primeFactors.sup id)).Prime ∧ ((p+1).primeFactors.sup id) ∣ p+1 ∧ ((p+1).primeFactors.sup id) < p := by
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  have d : 2 ∣ p+1 := by omega
  have mem : 2 ∈ (p+1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d,by omega⟩
  obtain ⟨r,hr,eq⟩ := Finset.exists_mem_eq_sup (p+1).primeFactors ⟨2,mem⟩ id
  have hm : ((p+1).primeFactors.sup id) ∈ (p+1).primeFactors := by simpa [eq] using hr
  obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp hm
  refine ⟨rp,rd,?_⟩
  have ne : ((p+1).primeFactors.sup id) ≠ p+1 := by
    rintro e
    rw [e] at rp
    have := hp.two_le
    have := (Nat.dvd_prime rp).mp d
    omega
  have le := Nat.le_of_dvd (Nat.succ_pos _) rd
  have diff : ((p+1).primeFactors.sup id) ≠ p := by
    intro e
    rw [e] at rd
    exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp rd))
  omega

lemma next_mem {n x : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2 ∣ n)
    (hx : x ∈ n.primeFactors) (hs : x ∉ S) (large : 2100≤x) :
    (x+1).primeFactors.sup id ≠ 2 → (x+1).primeFactors.sup id ∈ n.primeFactors := by
  intro two
  let r := (x+1).primeFactors.sup id
  have xp := Nat.prime_of_mem_primeFactors hx
  have xd := Nat.dvd_of_mem_primeFactors hx
  have h2 : x≠2 := by omega
  have xone : n.factorization x=1 := by
    have pos := xp.factorization_pos_of_dvd hn.2.ne' xd
    have lt : ¬2≤n.factorization x := fun h =>
      hs ((spec x).mpr ⟨xp,h2,(xp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    omega
  have comp : 1+x^n.factorization x ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ hx
  rw [xone,pow_one,Nat.add_comm] at comp
  obtain ⟨rp,rd,_⟩ := parent_spec xp h2
  exact Nat.mem_primeFactors.mpr ⟨rp,(rp.dvd_mul.mp (rd.trans comp)).resolve_left
    (fun h => two ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h)),hn.2.ne'⟩

private lemma count_le (f : ℕ → ℕ) (root : f 2=0)
    (step : let L := fun x : ℕ => (x+1).primeFactors.sup id
            let d := fun x : ℕ => (x+1)/L x
            ∀ x, x.Prime → x≠2 → f x=f (L x)+
              (if 2100≤L x ∧ d (L x)<d x ∧ ordCompl[2] (d x)≠1 then 1 else 0))
    {x : ℕ} (hp : x.Prime) : f x≤x := by
  let L := fun (x : ℕ) => (x+1).primeFactors.sup id
  let d := fun (x : ℕ) => (x+1)/L x
  let charge := fun (x : ℕ) => if 2100≤L x ∧ d (L x)<d x ∧ ordCompl[2] (d x)≠1 then 1 else 0
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x=2
    · simp [h,root]
    have ⟨pp,_,lt⟩ := parent_spec hp h
    have prev := ih _ lt pp
    rw [step x hp h]
    change f (L x)+charge x≤x
    change L x<x at lt
    change f (L x)≤L x at prev
    unfold charge
    split <;> omega

private lemma segment {n x : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hp : x.Prime) (hm : x∈n.primeFactors ∨ x=2) :
    ∃ r≤x, Relation.ReflTransGen
      (fun u v => 2100≤u ∧ u∈n.primeFactors ∧ u∉S ∧ (u+1).primeFactors.sup id=v) x r ∧
      r.Prime ∧ (r<2100 ∨ r∈S) := by
  let L := fun (x : ℕ) => (x+1).primeFactors.sup id
  let simple := fun (n : ℕ) (S : Finset ℕ) (x y : ℕ) => 2100≤x ∧ x∈n.primeFactors ∧ x∉S ∧ L x=y
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases low : x<2100
    · exact ⟨x,le_rfl,.refl,hp,Or.inl low⟩
    by_cases rep : x∈S
    · exact ⟨x,le_rfl,.refl,hp,Or.inr rep⟩
    have nx : x≠2 := by omega
    have mem := hm.resolve_right nx
    obtain ⟨pr,_,lt⟩ := parent_spec hp nx
    have nxt : L x∈n.primeFactors ∨ L x=2 := by
      by_cases h : L x=2
      · exact Or.inr h
      · exact Or.inl (next_mem hn spec mem rep (by omega) h)
    obtain ⟨r,rr,path,rp,endp⟩ := ih (L x) lt pr nxt
    exact ⟨r,rr.trans lt.le,path.head (show simple n S x (L x) from ⟨by omega,mem,rep,rfl⟩),rp,endp⟩

private lemma restart {n r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (rm : r∈S) (odd : Odd (n.factorization r)) (nt : (r+1).primeFactors.sup id≠2) :
    let y := (r+1).primeFactors.sup id
    y∈n.primeFactors ∧ (y∈S ∨
      (y∈n.primeFactors ∧ y≠2 ∧ y∉S ∧ ∃ q∈S, y∣1+q^n.factorization q)) := by
  let L := fun (x : ℕ) => (x+1).primeFactors.sup id
  let suppliedBy := fun (n : ℕ) (S : Finset ℕ) (p : ℕ) => p∈n.primeFactors ∧ p≠2 ∧ p∉S ∧ ∃ q∈S, p∣1+q^n.factorization q
  obtain ⟨rp,rt,rd⟩ := (spec r).mp rm
  have rmem := Nat.mem_primeFactors.mpr ⟨rp,(dvd_pow_self r (by decide : 2≠0)).trans rd,hn.2.ne'⟩
  obtain ⟨pp,pd,_⟩ := parent_spec rp rt
  have dvd : L r ∣ 1+r^n.factorization r := pd.trans (by
    simpa only [one_pow,Nat.add_comm 1] using odd.nat_add_dvd_pow_add_pow r 1)
  have comp : 1+r^n.factorization r ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ rmem
  have mem : L r∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨pp,
    (pp.dvd_mul.mp (dvd.trans comp)).resolve_left
      (fun h => nt ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h)),hn.2.ne'⟩
  by_cases rep : L r∈S
  · exact ⟨mem,Or.inl rep⟩
  · exact ⟨mem,Or.inr ⟨mem,nt,rep,r,rm,dvd⟩⟩

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1.H2 := by
  intro front tailBound t
  obtain ⟨A,front⟩ := front t
  obtain ⟨B,tailBound⟩ := tailBound t
  let C := max B 1100221
  refine ⟨44*(A+1)+A+C,?_⟩
  rintro p ⟨⟨n,S,h⟩,_⟩ f root step
  rcases h with ⟨hn,ns,spec,good,w,a4,n3,n5,n7,n19,univ,a16,a64,n31,small,
    n607,n223,n433,n991,n1213,n1783,n3967,tm,cap,pm,pt,ps,donor⟩
  let admissible := fun (t : Fin 1100221) (n : ℕ) (S : Finset ℕ) =>
    let w := fun (U : Finset ℕ) => ∏ z ∈ U, ((z:ℚ)+1)/((z:ℚ)-2-(U.card:ℚ))
    let good := fun (U : Finset ℕ) => ∀ z ∈ U, 128 ≤ z ∧ U.card+3 ≤ z
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n/2^a) ∧
    (∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2 ∣ n) ∧ good S ∧ w S ≤ 2101/2097 ∧
    4∣a ∧ 3∣n ∧ 5∣n ∧ 7∣n ∧ 19∣n ∧
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
    w N ≤ 2101/2097 → (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3=2) ∧
    ∀ z ∈ N, z%3=2 → Even (n.factorization z)) ∧
    16∣a ∧ a%64≠32 ∧ 31∣n ∧
    (∀ q : ℕ, q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31) ∧
    607∣n ∧ 223∣n ∧ ¬433∣n ∧ ¬991∣n ∧ ¬1213∣n ∧ ¬1783∣n ∧ ¬3967∣n ∧
    (t:ℕ)∈S ∧ S.card≤44
  let suppliedBy := fun (n : ℕ) (S : Finset ℕ) (p : ℕ) => p∈n.primeFactors ∧ p≠2 ∧ p∉S ∧ ∃ q∈S, p∣1+q^n.factorization q
  let L := fun (x : ℕ) => (x+1).primeFactors.sup id
  let d := fun (x : ℕ) => (x+1)/L x
  let charge := fun (x : ℕ) => if 2100≤L x ∧ d (L x)<d x ∧ ordCompl[2] (d x)≠1 then 1 else 0
  let simple := fun (n : ℕ) (S : Finset ℕ) (x y : ℕ) => 2100≤x ∧ x∈n.primeFactors ∧ x∉S ∧ L x=y
  let traversable := fun (n : ℕ) (S : Finset ℕ) (x y : ℕ) => 2100≤x ∧ x∈n.primeFactors ∧ (x∉S ∨ Odd (n.factorization x)) ∧ L x=y
  have adm : admissible t n S := ⟨hn,ns,spec,good,w,a4,n3,n5,n7,n19,univ,
    a16,a64,n31,small,n607,n223,n433,n991,n1213,n1783,n3967,tm,cap⟩
  have inlet : suppliedBy n S p := ⟨pm,pt,ps,donor⟩
  change ∀ x, x.Prime → x≠2 → f x=f (L x)+charge x at step
  let remaining (x : ℕ) := (S.filter (·≤x)).card
  have walk (x : ℕ) (path : Relation.ReflTransGen (traversable n S) p x)
      (xp : x.Prime) (start : x∈S ∨ suppliedBy n S x) :
      f x ≤ remaining x*(A+1)+A+C := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      have reach : ∃ r≤x, Relation.ReflTransGen (traversable n S) p r ∧
          r.Prime ∧ (r<2100 ∨ r∈S) ∧ f x≤f r+A := by
        rcases start with rep|src
        · exact ⟨x,le_rfl,path,xp,Or.inr rep,Nat.le_add_right ..⟩
        obtain ⟨r,le,seg,rp,stop⟩ := segment hn spec xp (Or.inl src.1)
        have extended := Relation.ReflTransGen.mono (fun a b (e : simple n S a b) =>
          (show traversable n S a b from ⟨e.1,e.2.1,Or.inl e.2.2.1,e.2.2.2⟩)) x r seg
        apply Exists.intro r
        refine ⟨le,path.trans extended,rp,stop,front n S x r adm src seg stop f ?_⟩
        rintro u _ ⟨ul,um,_,rfl⟩
        exact step _ (Nat.prime_of_mem_primeFactors um) (by omega)
      obtain ⟨r,le,rpath,rp,stop,pre⟩ := reach
      by_cases low : r<1100221
      · have lower := count_le f root step rp
        have cc : 1100221≤C := le_max_right ..
        clear * - pre lower cc low
        omega
      have high := Nat.le_of_not_lt low
      have large := (by decide : 2100≤1100221).trans high
      have rm : r∈S := stop.resolve_left (Nat.not_lt.mpr large)
      by_cases even : Even (n.factorization r)
      · have rest := tailBound n S p r adm inlet rpath high rm even f root step
        have cc : B≤C := le_max_left ..
        clear * - pre rest cc
        omega
      have rt : r≠2 := Nat.ne_of_gt ((by decide : 2<2100).trans_le large)
      have odd := Nat.not_even_iff_odd.mp even
      obtain ⟨pp,_,lt⟩ := parent_spec rp rt
      change L r<r at lt
      have edgeCount : f r≤f (L r)+1 := by rw [step r rp rt]; unfold charge; split <;> omega
      by_cases nt : L r=2
      · rw [nt,root] at edgeCount
        have cc : 1100221≤C := le_max_right ..
        clear * - pre edgeCount cc
        omega
      obtain ⟨_,nextStart⟩ := restart hn spec rm odd nt
      obtain ⟨_,_,rd⟩ := (spec r).mp rm
      have rmem := Nat.mem_primeFactors.mpr ⟨rp,(dvd_pow_self r (by decide : 2≠0)).trans rd,hn.2.ne'⟩
      have cont := ih (L r) (lt.trans_le le) (rpath.tail
        (show traversable n S r (L r) from ⟨large,rmem,Or.inr odd,rfl⟩)) pp nextStart
      have inc : insert r (S.filter (·≤L r)) ⊆ S.filter (·≤x) := by
        apply Finset.insert_subset (Finset.mem_filter.mpr ⟨rm,le⟩)
        intro z zm
        have ⟨zs,zl⟩ := Finset.mem_filter.mp zm
        exact Finset.mem_filter.mpr ⟨zs,zl.trans (lt.le.trans le)⟩
      have rank := Finset.card_le_card inc
      rw [Finset.card_insert_of_notMem (by simp [lt.not_ge])] at rank
      change remaining (L r)+1≤remaining x at rank
      have budget := Nat.mul_le_mul_right (A+1) rank
      rw [Nat.add_mul,one_mul] at budget
      clear * - budget pre edgeCount cont
      omega
  have full := walk p .refl (Nat.prime_of_mem_primeFactors pm) (Or.inr inlet)
  have card : remaining p≤44 := (Finset.card_filter_le ..).trans cap
  have := Nat.mul_le_mul_right (A+1) card
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H2_R3
