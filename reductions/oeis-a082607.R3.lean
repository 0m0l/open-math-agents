import OMAStatements.S_oeis_a082607

/-!
Two-edge incidences and exceptional descents for A082607.
Credit: @qtyan0721. The finite-neighbour observation is due to RiverMint78.
The injectivity and finite_hits proofs below follow @shika198610, PR #181102.
The three quantitative statements are open. In particular the incidence
condition concerns membership only, with no assumption on the exit chosen.
-/

namespace OMA.R_oeis_a082607_R3
open OMA.S_oeis_a082607

theorem injective_walk {a : ℕ → ℕ} (ha : IsA082607 a) : Function.Injective a := by
  intro i j h
  by_contra hij
  wlog hlt : i < j generalizing i j
  · exact this h.symm (Ne.symm hij) (by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  exact (ha.2 j).1.1 i (by omega) h

/-- The indices visiting a neighbor of an omitted center form a finite set. -/
theorem finite_hits {a : ℕ → ℕ} (ha : IsA082607 a) {k : ℕ}
    (hk : k ∉ Set.range a) :
    {i : ℕ | ∃ s : ℕ, k * a i = s^2+1}.Finite := by
  have hinj : Function.Injective (fun i : ℕ => a (i+1)) :=
    (injective_walk ha).comp (fun _ _ h => by simpa using h)
  apply ((Set.finite_Iic k).preimage hinj.injOn).subset
  intro i hi
  exact (ha.2 i).2 ⟨fun j _ e => hk ⟨j,e⟩, hi⟩


/-- Folding a non-steep arrival produces a common neighbour below the landing.
The two exclusions in the conclusion are at the level of root pairs. -/
theorem fold {p q t s r : ℕ} (hq : 2 ≤ q) (edge : p*q = t^2+1)
    (lt : t+r < 2*q) (sr : s<r)
    (ts : t≠s) (tr : t≠r) :
    ∃ v u w : ℕ, v<q ∧ v*p=w^2+1 ∧ v*q=u^2+1 ∧
      u+s≠q ∧ u+r≠q := by
  have ht : 0<t := by
    by_contra! nt
    have z : t=0 := by omega
    rw [z] at edge
    rcases Nat.eq_zero_or_pos p with h|h
    · simp [h] at edge
    have := Nat.mul_le_mul h hq
    norm_num at this edge
    omega
  have hsum : 2*t ≤ p+q := by
    nlinarith [sq_nonneg ((p:ℤ) - q)]
  let v := p+q-2*t
  have ev : v+2*t=p+q := Nat.sub_add_cancel hsum
  have hw : ∃ w : ℕ, v*p=w^2+1 := by
    rcases le_total t p with h|h
    · refine ⟨p-t, ?_⟩
      have h' := Nat.sub_add_cancel h
      nlinarith only [congrArg (· * p) ev, edge, congrArg (· ^ 2) h', congrArg (· * t) h']
    · refine ⟨t-p, ?_⟩
      have h' := Nat.sub_add_cancel h
      nlinarith only [congrArg (· * p) ev, edge, congrArg (· ^ 2) h', congrArg (· * p) h']
  obtain ⟨w,hw⟩ := hw
  have hu : ∃ u : ℕ, v*q=u^2+1 ∧ u<q ∧ u+s≠q ∧ u+r≠q := by
    rcases le_total t q with h|h
    · refine ⟨q-t, ?_, by omega, by omega, by omega⟩
      have h' := Nat.sub_add_cancel h
      nlinarith only [congrArg (· * q) ev, edge, congrArg (· ^ 2) h', congrArg (· * t) h']
    · refine ⟨t-q, ?_, by omega, by omega, by omega⟩
      have h' := Nat.sub_add_cancel h
      nlinarith only [congrArg (· * q) ev, edge, congrArg (· ^ 2) h', congrArg (· * q) h']
  obtain ⟨u,hu,uq,us,ur⟩ := hu
  refine ⟨v,u,w,?_,hw,hu,us,ur⟩
  by_contra! bad
  nlinarith [Nat.mul_le_mul_right q bad, Nat.pow_le_pow_left (show u+1 ≤ q by omega) 2]

theorem large_incoming {p q t r : ℕ} (hq : 0<q) (edge : p*q=t^2+1)
    (lo : 2*q ≤ t+r) (small : r<q) : 4*q ≤ p+4*r := by
  by_contra! bad
  have h := Nat.mul_lt_mul_of_pos_right bad hq
  have z : (2*q-r)+r = 2*q := Nat.sub_add_cancel (by omega)
  nlinarith only [h, edge, Nat.pow_le_pow_left (show 2*q-r ≤ t by omega) 2,
    congrArg (· ^ 2) z, congrArg (· * r) z, Nat.zero_le (r^2)]

theorem scale {p q r y R : ℕ} (large : 16*R^4 < q) (hy : y ≤ 2*R^2)
    (e : y*q=r^2+1) (hp : 4*q ≤ p+4*r) : 4*R*q ≤ R*p+2*q := by
  have small : 2*R*r ≤ q := by
    have h : (2*R*r)^2 ≤ 8*R^4*q := by
      have h1 : r^2 ≤ 2*R^2*q := by
        have := Nat.mul_le_mul_right q hy
        omega
      nlinarith only [Nat.mul_le_mul_left (4*R^2) h1]
    by_contra! bad
    have h2 := Nat.mul_le_mul_right q (show 8*R^4 ≤ q by omega)
    nlinarith only [h, h2, Nat.pow_lt_pow_left bad (by decide : 2≠0)]
  nlinarith only [small, Nat.mul_le_mul_left R hp]

/-- A missed cheaper candidate forces either a near-fourfold incoming drop
or a third root pair already represented before the landing. -/
theorem alternatives {a : ℕ → ℕ} (ha : IsA082607 a) {i y r R : ℕ}
    (rp : 1 ≤ R) (large : 16*R^4 < a (i+1)) (hy : y ≤ 2*R^2)
    (e : y*a (i+1)=r^2+1) (fresh : ∀ j ≤ i+2, a j ≠ y) :
    a (i+2) < y ∧
    (4*R*a (i+1) ≤ R*a i+2*a (i+1) ∨
      ∃ j ≤ i, ∃ s u : ℕ, a j < a (i+1) ∧
        a (i+2)*a (i+1)=s^2+1 ∧ a j*a (i+1)=u^2+1 ∧
        u+s≠a (i+1) ∧ u+r≠a (i+1)) := by
  have cy : a (i+2)<y := lt_of_le_of_ne
    ((ha.2 (i+1)).2 ⟨fun j hj => fresh j (by omega), r,e⟩) (fresh _ le_rfl)
  refine ⟨cy, ?_⟩
  obtain ⟨t,ht⟩ := (ha.2 i).1.2
  rw [Nat.mul_comm] at ht
  obtain ⟨s,hs⟩ := (ha.2 (i+1)).1.2
  have q2 : 2 ≤ a (i+1) := by
    have h := Nat.pow_le_pow_left rp 4
    norm_num at h
    omega
  have yq : y<a (i+1) := by
    have h : R^2 ≤ R^4 := Nat.pow_le_pow_right rp (by decide)
    omega
  have rq : r < a (i+1) := by
    by_contra! bad
    have h := Nat.mul_le_mul_right (a (i+1)) yq.le
    nlinarith only [h, e, Nat.pow_le_pow_left bad 2]
  have sr : s < r := by
    by_contra! bad
    have h := Nat.mul_lt_mul_of_pos_right cy (show 0<a (i+1) by omega)
    have h' := Nat.pow_le_pow_left bad 2
    nlinarith only [hs, e, h, h']
  rcases le_or_gt (2*a (i+1)) (t+r) with h|h
  · exact Or.inl (scale large hy e (large_incoming (by omega) ht h rq))
  right
  have ts : t≠s := by
    intro eq
    rw [eq, ← hs] at ht
    exact (ha.2 (i+1)).1.1 _ (by omega : i ≤ i+1)
      (Nat.eq_of_mul_eq_mul_right (by omega : 0<a (i+1)) ht)
  have tr : t≠r := by
    intro eq
    rw [eq, ← e] at ht
    exact fresh i (by omega) (Nat.eq_of_mul_eq_mul_right (by omega : 0<a (i+1)) ht)
  obtain ⟨v,u,w,vq,vp,vu,us,ur⟩ := fold q2 ht h sr ts tr
  have spent : ∃ j ≤ i, a j=v := by
    by_contra! never
    exact (not_le_of_gt vq) ((ha.2 i).2 ⟨never,w,vp⟩)
  obtain ⟨j,hj,eq⟩ := spent
  exact ⟨j,hj,s,u,eq.symm ▸ vq,hs,by rw [eq];exact vu,us,ur⟩

/-- Two-edge incidence, independent of order. The intermediate values may
repeat. Only the large outer vertices have to be distinct. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsA082607 a → ∀ d : ℕ, InA008784 d →
  ∀ L : ℕ, ∃ R ≥ L, ∃ S : Finset ℕ, 2*R < S.card ∧ ∀ i ∈ S,
    16*R^4 < a (i+1) ∧ ∃ y r b : ℕ, R^2 < y ∧ y ≤ 2*R^2 ∧
      d*y=b^2+1 ∧ y*a (i+1)=r^2+1

/-- A very large drop immediately preceded by a drop of factor at least
four minus two divided by R. There is no target parameter. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsA082607 a →
  ∃ L : ℕ, ∀ R ≥ L, ∀ S : Finset ℕ, (∀ i ∈ S,
    16*R^4 < a (i+1) ∧ a (i+2)<2*R^2 ∧
    4*R*a (i+1) ≤ R*a i+2*a (i+1)) → S.card ≤ R

/-- A large drop with an unspent small alternative and a previously spent
lower neighbour from a third root pair. Again no target is specified. -/
def H3 : Prop := ∀ a : ℕ → ℕ, IsA082607 a →
  ∃ L : ℕ, ∀ R ≥ L, ∀ S : Finset ℕ, (∀ i ∈ S,
    16*R^4 < a (i+1) ∧ R*a i+2*a (i+1) < 4*R*a (i+1) ∧
    ∃ y r : ℕ, R^2<y ∧ y≤2*R^2 ∧ y*a (i+1)=r^2+1 ∧
      (∀ l ≤ i+2, a l≠y) ∧ a (i+2)<y ∧
      ∃ j ≤ i, ∃ s u : ℕ, a j < a (i+1) ∧
        a (i+2)*a (i+1)=s^2+1 ∧ a j*a (i+1)=u^2+1 ∧
        u+s≠a (i+1) ∧ u+r≠a (i+1)) → S.card ≤ R

/-- Finite, local version. No global omission is assumed. If no two-hop
intermediate was used through the exit of its witness, the entire sample
fits in the two exceptional budgets. -/
theorem sample_bound {a : ℕ → ℕ} (ha : IsA082607 a) {R : ℕ} (rp : 1 ≤ R)
    (doubleDrop : ∀ S : Finset ℕ, (∀ i ∈ S, 16*R^4 < a (i+1) ∧
      a (i+2)<2*R^2 ∧ 4*R*a (i+1) ≤ R*a i+2*a (i+1)) → S.card ≤ R)
    (third : ∀ S : Finset ℕ, (∀ i ∈ S,
      16*R^4 < a (i+1) ∧ R*a i+2*a (i+1) < 4*R*a (i+1) ∧
      ∃ y r : ℕ, R^2<y ∧ y≤2*R^2 ∧ y*a (i+1)=r^2+1 ∧
        (∀ l ≤ i+2, a l≠y) ∧ a (i+2)<y ∧
        ∃ j ≤ i, ∃ s u : ℕ, a j < a (i+1) ∧
          a (i+2)*a (i+1)=s^2+1 ∧ a j*a (i+1)=u^2+1 ∧
          u+s≠a (i+1) ∧ u+r≠a (i+1)) → S.card ≤ R)
    (S : Finset ℕ) (hS : ∀ i ∈ S, 16*R^4 < a (i+1) ∧
      ∃ y r : ℕ, R^2 < y ∧ y ≤ 2*R^2 ∧ y*a (i+1)=r^2+1 ∧
        ∀ j ≤ i+2, a j≠y) : S.card ≤ 2*R := by
  let f := fun i : ℕ => 4*R*a (i+1) ≤ R*a i+2*a (i+1)
  have one : (S.filter f).card ≤ R := by
    apply doubleDrop
    intro i hi
    obtain ⟨inS,hf⟩ := Finset.mem_filter.mp hi
    obtain ⟨big,y,r,_,hy,e,fr⟩ := hS i inS
    exact ⟨big,lt_of_lt_of_le (alternatives ha rp big hy e fr).1 hy,hf⟩
  have two : (S.filter (fun i => ¬ f i)).card ≤ R := by
    apply third
    intro i hi
    obtain ⟨inS,hf⟩ := Finset.mem_filter.mp hi
    obtain ⟨big,y,r,lo,hy,e,fr⟩ := hS i inS
    obtain ⟨cy,alt⟩ := alternatives ha rp big hy e fr
    exact ⟨big,lt_of_not_ge hf,y,r,lo,hy,e,fr,cy,alt.resolve_left hf⟩
  have total := Finset.card_filter_add_card_filter_not (s:=S) f
  omega

theorem surj (inc : H1) (dd : H2) (triple : H3)
    {a : ℕ → ℕ} (ha : IsA082607 a) {d : ℕ} (hd : InA008784 d) : d ∈ Set.range a := by
  by_contra hm
  obtain ⟨B,bound⟩ := ((finite_hits ha hm).image a).bddAbove
  obtain ⟨L,hl⟩ := dd a ha
  obtain ⟨M,hM⟩ := triple a ha
  obtain ⟨R,hr,S,sz,hy⟩ := inc a ha d hd (B+L+M+1)
  apply (not_le_of_gt sz)
  apply sample_bound ha (by omega) (hl R (by omega)) (hM R (by omega))
  intro i hi
  obtain ⟨big,y,r,b,lo,up,dy,yq⟩ := hy i hi
  refine ⟨big,y,r,lo,up,yq,?_⟩
  intro j _ eq
  have by' := bound (show y ∈ a '' {i : ℕ | ∃ s : ℕ, d*a i=s^2+1} from
    ⟨j,⟨b,by rw [eq];exact dy⟩,eq⟩)
  change y ≤ B at by'
  have r2 : R ≤ R^2 := by nlinarith
  omega

-- Forward inclusion as in the accepted step oeis-a082607.R1.H1.
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a082607.main := by
  intro inc dd triple a ha
  refine ⟨injective_walk ha, Set.ext fun d => ⟨?_,fun hd => surj inc dd triple ha hd⟩⟩
  rintro ⟨n,rfl⟩
  change InA008784 (a n)
  rcases n with _ | m
  · rw [ha.1]
    exact ⟨one_pos, 0, Subsingleton.elim _ _⟩
  obtain ⟨s,hs⟩ := (ha.2 m).1.2
  exact ⟨by nlinarith, s, eq_neg_of_add_eq_zero_left
    (by simpa using congrArg (Nat.cast : ℕ → ZMod (a (m + 1))) hs.symm)⟩

end OMA.R_oeis_a082607_R3
