import OMAReductions.R_Erdos564_erdos_564_R2

/-!
# Quadratic removal for four-colour triple systems

A linearly large host with at most quadratically many discordant four-sets
suffices for the Ramsey comparison. We prove the quantitative extraction
by localizing colour differences, sampling, and removing exceptional triples.
Disjoint exceptional triples give an exact quadratic-count example.
-/
namespace OMA.R_Erdos564_erdos_564_R2_H2_R3
open Finset
variable {V : Type*} [DecidableEq V]
private def discord (f : Finset V → Fin 4) (z : Finset V) : Prop :=
  ∃ e ⊆ z, e.card=3 ∧ ∃ t ⊆ z, t.card=3 ∧ f e≠f t

open scoped Classical in
private noncomputable def bad (f : Finset V → Fin 4) (s : Finset V) :=
  (s.powersetCard 4).filter (discord f)

private theorem localize (f : Finset V → Fin 4) (s : Finset V) (e t : Finset V)
    (es : e⊆s) (ts : t⊆s) (ec : e.card=3) (tc : t.card=3) (diff : f e≠f t) :
    ∃ z ⊆ s, z.card=4 ∧ discord f z := by
  classical
  generalize size : (e \ t).card = k
  induction k using Nat.strong_induction_on generalizing e with
  | h k ih =>
    have neq : e≠t := fun z => diff (congrArg f z)
    have no1 : ¬e⊆t := fun sub => neq (eq_of_subset_of_card_le sub (by omega))
    have no2 : ¬t⊆e := fun sub => neq (eq_of_subset_of_card_le sub (by omega)).symm
    obtain ⟨a,ae,at'⟩ := not_subset.mp no1
    obtain ⟨b,bt,be⟩ := not_subset.mp no2
    let u := insert b (e.erase a)
    have us : u⊆s := insert_subset (ts bt) ((erase_subset _ _).trans es)
    have bu : b∉e.erase a := fun h => be (mem_of_mem_erase h)
    have uc : u.card=3 := by simp [u,card_insert_of_notMem bu,card_erase_of_mem ae,ec]
    by_cases c : f e=f u
    · have er : u \ t=(e \ t).erase a := by ext w;simp [u];grind
      have am : a∈e \ t := mem_sdiff.mpr ⟨ae,at'⟩
      have lt : (u \ t).card<k := by rw [er,card_erase_of_mem am,←size];have := card_pos.mpr ⟨a,am⟩;omega
      exact ih _ lt u us uc (fun eq => diff (c.trans eq)) rfl
    · refine ⟨insert b e,insert_subset (ts bt) es,by simp [card_insert_of_notMem be,ec],e,subset_insert _ _,ec,u,?_,uc,c⟩
      exact insert_subset_insert _ (erase_subset _ _)

private theorem counted_pairs (f : Finset V → Fin 4) (s : Finset V) (big : 6 ≤ s.card) (b : Fin 4) :
    let A := (s.powersetCard 3).filter (fun e => f e=b)
    let B := (s.powersetCard 3).filter (fun e => f e≠b)
    A.card*B.card  ≤  100*(bad f s).card*(s.card-4).choose 2 := by
  classical
  intro A B
  let sext (z : Finset V) := ((s \ z).powersetCard 2).image (fun w => z∪w)
  let C := (bad f s).biUnion sext
  have rep {e t : Finset V} (ea : e∈A) (tb : t∈B) :
      ∃ v∈C, e∈v.powersetCard 3 ∧ t∈v.powersetCard 3 := by
    obtain ⟨⟨es,ec⟩,eb⟩ := (mem_filter.mp ea).imp_left mem_powersetCard.mp
    obtain ⟨⟨ts,tc⟩,nt⟩ := (mem_filter.mp tb).imp_left mem_powersetCard.mp
    have bound := card_union_le e t
    obtain ⟨v,inc,vs,vc⟩ := exists_subsuperset_card_eq (union_subset es ts) (by omega : (e∪t).card ≤ 6) big
    have ev := (subset_union_left (s₂:=t)).trans inc
    have tv := (subset_union_right (s₁:=e)).trans inc
    obtain ⟨z,zv,zc,zd⟩ := localize f v e t ev tv ec tc (fun eq => nt (eq.symm.trans eb))
    have zb : z∈bad f s := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨zv.trans vs,zc⟩,zd⟩
    have residual : v \ z∈(s \ z).powersetCard 2 :=
      mem_powersetCard.mpr ⟨fun i h => mem_sdiff.mpr ⟨vs (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩,
        by rw [card_sdiff_of_subset zv,vc,zc]⟩
    have unionEq : z∪(v \ z)=v := by ext w;simp;grind
    exact ⟨v,mem_biUnion.mpr ⟨z,zb,mem_image.mpr ⟨v \ z,residual,unionEq⟩⟩,
      mem_powersetCard.mpr ⟨ev,ec⟩,mem_powersetCard.mpr ⟨tv,tc⟩⟩
  let pairs (v : Finset V) := ((v.powersetCard 3).filter (fun e => f e=b)) ×ˢ
    ((v.powersetCard 3).filter (fun e => f e≠b))
  have incl : A ×ˢ B ⊆ C.biUnion pairs := by
    rintro ⟨e,t⟩ et
    obtain ⟨ea,tb⟩ := mem_product.mp et
    obtain ⟨v,vC,ve,vt⟩ := rep ea tb
    exact mem_biUnion.mpr ⟨v,vC,mem_product.mpr ⟨mem_filter.mpr ⟨ve,(mem_filter.mp ea).2⟩,
      mem_filter.mpr ⟨vt,(mem_filter.mp tb).2⟩⟩⟩
  have six {v : Finset V} (iv : v∈C) : v.card=6 := by
    obtain ⟨z,zb,iz⟩ := mem_biUnion.mp iv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp iz
    obtain ⟨zs,zc⟩ := mem_powersetCard.mp (mem_filter.mp zb).1
    obtain ⟨ws,wc⟩ := mem_powersetCard.mp hw
    have dis : Disjoint z w := disjoint_left.mpr (fun i zi wi => (mem_sdiff.mp (ws wi)).2 zi)
    rw [card_union_of_disjoint dis,zc,wc]
  have pc (v : Finset V) (vc : v∈C) : (pairs v).card ≤ 100 := by
    let D := v.powersetCard 3
    have total := card_filter_add_card_filter_not (s:=D) (fun e => f e=b)
    have td : D.card=20 := by simp only [D,card_powersetCard,six vc];decide
    let x := (D.filter (fun e => f e=b)).card
    let y := (D.filter (fun e => f e≠b)).card
    have xy : x+y=20 := total.trans td
    have xy' : (x:ℤ)+y=20 := by exact_mod_cast xy
    have bound : (x:ℤ)*y ≤ 100 := by nlinarith [sq_nonneg ((x:ℤ)-y)]
    change ((D.filter _ ) ×ˢ (D.filter _)).card ≤ 100
    rw [card_product]
    exact_mod_cast bound
  have cc : C.card ≤ (bad f s).card*(s.card-4).choose 2 := by
    apply card_biUnion_le_card_mul
    intro z zb
    obtain ⟨zs,zc⟩ := mem_powersetCard.mp (mem_filter.mp zb).1
    apply (card_image_le).trans
    rw [card_powersetCard,card_sdiff_of_subset zs,zc]
  have bC := (card_le_card incl).trans (card_biUnion_le_card_mul C pairs 100 pc)
  rw [card_product] at bC
  nlinarith only [bC,Nat.mul_le_mul_right 100 cc]


private theorem combinatorial_ratio (m : ℕ) (pos : 0 < m) : m*(m-4).choose 2  ≤  3*m.choose 3 := by
  have bound := Nat.mul_le_mul_left m (Nat.choose_le_choose 2 (show m-4  ≤  m-1 by omega))
  have eq := Nat.add_one_mul_choose_eq (m-1) 2
  rw [show m-1+1=m by omega] at eq
  change m*(m-1).choose 2=m.choose 3*3 at eq
  exact bound.trans (by rw [eq,Nat.mul_comm])

/-- If D four-sets carry conflicting triple colors, some color misses
at most 1200 D/m triples on a host with m≥6 vertices. -/
theorem stability (f : Finset V → Fin 4) (s : Finset V) (big : 6 ≤ s.card) :
    ∃ b : Fin 4, s.card*((s.powersetCard 3).filter (fun e => f e≠b)).card  ≤  1200*(bad f s).card := by
  classical
  let E := s.powersetCard 3
  let size (b : Fin 4) := (E.filter (fun e => f e=b)).card
  obtain ⟨b,_,top⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4)) size univ_nonempty
  let t := (E.filter (fun e => f e≠b)).card
  let m := s.card
  let D := (bad f s).card
  have total : E.card = ∑ i : Fin 4,size i := Finset.card_eq_sum_card_fiberwise (f:=f)
    (s:=E) (t:=(univ : Finset (Fin 4))) (fun _ _ => mem_univ _)
  have max : m.choose 3  ≤  4*size b := by
    change s.card.choose 3  ≤  4*size b
    calc
      _ = E.card := (card_powersetCard 3 s).symm
      _ = _ := total
      _  ≤  ∑ _i : Fin 4, size b := sum_le_sum (fun i hi => top i hi)
      _ = _ := by simp
  have cnt := counted_pairs f s big b
  change size b*t  ≤  100*D*(m-4).choose 2 at cnt
  have ratio := combinatorial_ratio m (by dsimp [m];omega)
  have both : (m*t)*(m.choose 3)  ≤  (1200*D)*(m.choose 3) := by
    calc
      _  ≤  (4*size b)*t*m := by
        have z := Nat.mul_le_mul_right (m*t) max
        nlinarith only [z]
      _  ≤  (400*D)*(m*(m-4).choose 2) := by
        have z := Nat.mul_le_mul_right (4*m) cnt
        nlinarith only [z]
      _  ≤  _ := by
        have z := Nat.mul_le_mul_left (400*D) ratio
        nlinarith only [z]
  exact ⟨b,Nat.le_of_mul_le_mul_right both (Nat.choose_pos (by dsimp [m];omega))⟩

/-- Deleting at most one chosen vertex per exceptional triple leaves
a monochromatic subset. The cost is charged to discordant four-sets. -/
theorem removal (f : Finset V → Fin 4) (s : Finset V) (big : 6 ≤ s.card) :
    ∃ u⊆s, ∃ b : Fin 4, s.card*(s.card-u.card)  ≤  1200*(bad f s).card ∧
      ∀ e⊆u, e.card=3 → f e=b := by
  classical
  obtain ⟨b,bound⟩ := stability f s big
  let B := (s.powersetCard 3).filter (fun e => f e≠b)
  have non (e : B) : e.val.Nonempty :=
    card_pos.mp (by have z := (mem_powersetCard.mp (mem_filter.mp e.prop).1).2;omega)
  let pick (e : B) := (non e).choose
  let X := (univ : Finset B).image pick
  have sub : X⊆s := by
    intro v hv
    obtain ⟨e,_,rfl⟩ := mem_image.mp hv
    exact (mem_powersetCard.mp (mem_filter.mp e.prop).1).1 (non e).choose_spec
  have cap : X.card ≤ B.card := (card_image_le).trans (by simp)
  refine ⟨s \ X,sdiff_subset,b,?_,?_⟩
  · rw [card_sdiff_of_subset sub,show s.card-(s.card-X.card)=X.card by have := card_le_card sub;omega]
    exact (Nat.mul_le_mul_left _ cap).trans bound
  · intro e inc card
    by_contra col
    have eb : e∈B := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨inc.trans sdiff_subset,card⟩,col⟩
    let t : B := ⟨e,eb⟩
    have inside := inc (non t).choose_spec
    exact (mem_sdiff.mp inside).2 (mem_image.mpr ⟨t,mem_univ _,rfl⟩)


private theorem extensions {e s : Finset V} (es : e⊆s) {h : ℕ} (h0 : e.card  ≤  h) :
    ((s.powersetCard h).filter (fun v => e⊆v)).card=(s.card-e.card).choose (h-e.card) := by
  classical
  let T := (s \ e).powersetCard (h-e.card)
  have equ : (s.powersetCard h).filter (fun v => e⊆v) = T.image (fun w => w∪e) := by
    ext v
    constructor
    · intro hz
      obtain ⟨vm,ev⟩ := mem_filter.mp hz
      obtain ⟨vs,vc⟩ := mem_powersetCard.mp vm
      exact mem_image.mpr ⟨v \ e,mem_powersetCard.mpr ⟨fun z hz => mem_sdiff.mpr
        ⟨vs (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩,by rw [card_sdiff_of_subset ev,vc]⟩,sdiff_union_of_subset ev⟩
    · intro hz
      obtain ⟨w,wm,rfl⟩ := mem_image.mp hz
      obtain ⟨ws,wc⟩ := mem_powersetCard.mp wm
      have dis : Disjoint w e := disjoint_left.mpr (fun z wz ez => (mem_sdiff.mp (ws wz)).2 ez)
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (ws.trans sdiff_subset) es,
        by rw [card_union_of_disjoint dis,wc];omega⟩,subset_union_right⟩
  have inj : Set.InjOn (fun w : Finset V => w∪e) T := by
    intro a ha b hb eq
    have ab := (mem_powersetCard.mp ha).1
    have bb := (mem_powersetCard.mp hb).1
    change a∪e=b∪e at eq
    ext z
    constructor
    · intro za
      exact (mem_union.mp (show z∈b∪e by rw [←eq];exact mem_union_left e za)).resolve_right (mem_sdiff.mp (ab za)).2
    · intro zb
      exact (mem_union.mp (show z∈a∪e by rw [eq];exact mem_union_left e zb)).resolve_right (mem_sdiff.mp (bb zb)).2
  rw [equ,card_image_of_injOn inj]
  simp only [T,card_powersetCard,card_sdiff_of_subset es]

/-- Averaging over subsets of exactly h vertices preserves the density
of a specified family of triples, with binomial coefficients on both sides. -/
theorem sample_triples {s : Finset V} (B : Finset (Finset V)) (sub : B⊆s.powersetCard 3)
    {h : ℕ} (lo : 3 ≤ h) (hi : h ≤ s.card) :
    ∃ w⊆s, w.card=h ∧ ((B.filter (fun e => e⊆w)).card)*s.card.choose 3  ≤  B.card*h.choose 3 := by
  classical
  let U := s.powersetCard h
  let num (w : Finset V) := (B.filter (fun e => e⊆w)).card
  have double : ∑ w∈U,num w=B.card*(s.card-3).choose (h-3) := by
    calc
      _ = ∑ w∈U, ∑ e∈B, if e⊆w then 1 else 0 := by simp only [num,Finset.card_filter]
      _ = ∑ e∈B, ∑ w∈U, if e⊆w then 1 else 0 := sum_comm
      _ = ∑ e∈B,(s.card-3).choose (h-3) := by
        apply sum_congr rfl
        intro e eb
        obtain ⟨es,ec⟩ := mem_powersetCard.mp (sub eb)
        rw [← Finset.card_filter]
        simpa only [U,ec] using extensions es (show e.card ≤ h by omega)
      _ = _ := by simp
  have uc : U.card=s.card.choose h := card_powersetCard _ _
  have un : U.Nonempty := card_pos.mp (uc ▸ Nat.choose_pos hi)
  obtain ⟨w,wu,min⟩ := exists_min_image U num un
  have low : U.card*num w  ≤  ∑ v∈U,num v := by
    calc
      _ = ∑ _v∈U,num w := by simp
      _  ≤  _ := sum_le_sum (fun v hv => min _ hv)
  rw [uc,double] at low
  have z := Nat.mul_le_mul_right (s.card.choose 3) low
  have eq := Nat.choose_mul (n:=s.card) lo
  have pass : (s.card.choose h)*(num w*s.card.choose 3)  ≤  (s.card.choose h)*(B.card*h.choose 3) := by
    nlinarith only [z,congrArg (fun a : ℕ => B.card*a) eq]
  obtain ⟨ws,wc⟩ := mem_powersetCard.mp wu
  exact ⟨w,ws,wc,Nat.le_of_mul_le_mul_left pass (Nat.choose_pos hi)⟩

private theorem scaling_choose_three {r h m : ℕ} (h3 : 3 ≤ h) (fit : r*h ≤ m) :
    r^3*h.choose 3  ≤  m.choose 3 := by
  have desc (n : ℕ) : n*(n-1)*(n-2)=6*n.choose 3 := by
    have z := Nat.descFactorial_eq_factorial_mul_choose n 3
    simpa [Nat.descFactorial_succ, Nat.factorial, Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using z
  have a : r*(h-1)  ≤  m-1 := by
    by_cases rp : r=0
    · simp [rp]
    have eq : r*(h-1)+r=r*h := by rw [←Nat.mul_succ];congr 1;omega
    omega
  have b : r*(h-2)  ≤  m-2 := by
    by_cases rp : r=0
    · simp [rp]
    have eq : r*(h-2)+2*r=r*h := by
      rw [Nat.mul_comm 2 r,←Nat.mul_add];congr 1;omega
    omega
  have z := Nat.mul_le_mul (Nat.mul_le_mul fit a) b
  nlinarith only [z,desc m,congrArg (fun z : ℕ => r^3*z) (desc h)]


private theorem avoid {s : Finset V} (B : Finset (Finset V)) (sub : B⊆s.powersetCard 3) :
    ∃ u⊆s, s.card ≤ u.card+B.card ∧ ∀ e∈B, ¬e⊆u := by
  classical
  have non (e : B) : e.val.Nonempty :=
    card_pos.mp (by have z := (mem_powersetCard.mp (sub e.prop)).2;omega)
  let pick (e : B) := (non e).choose
  let X := (univ : Finset B).image pick
  have cap : X.card ≤ B.card := card_image_le.trans (by simp)
  have sz := card_le_card_sdiff_add_card (s:=s) (t:=X)
  refine ⟨s \ X,sdiff_subset,by omega,?_⟩
  intro e eb inc
  let t : B := ⟨e,eb⟩
  exact (mem_sdiff.mp (inc (non t).choose_spec)).2 (mem_image.mpr ⟨t,mem_univ _,rfl⟩)

/-- At arbitrary quadratic defect density C, a host of m vertices still
contains a linear monochromatic subset. One may use any sampling factor
r with r² ≥ 4800 C; the retained size is at least floor(floor(m/r)/2). -/
theorem quadratic_removal (f : Finset V → Fin 4) (s : Finset V) {C r : ℕ}
    (rp : 0<r) (limit : 4800*C ≤ r^2) (big : 6*r ≤ s.card) (defect : (bad f s).card ≤ C*s.card^2) :
    ∃ u⊆s, s.card/r/2  ≤  u.card ∧ ∃ b : Fin 4, ∀ e⊆u, e.card=3 → f e=b := by
  classical
  let m := s.card
  let h := m/r
  have fit : r*h ≤ m := Nat.mul_div_le m r
  have h6 : 6 ≤ h := (Nat.le_div_iff_mul_le rp).mpr big
  have hm : h ≤ m := Nat.div_le_self _ _
  have pos : 0 < m := by omega
  have bigm : 6 ≤ m := by omega
  have high : m ≤ 2*h*r := by
    have identity := Nat.mod_add_div m r
    have rem := Nat.mod_lt m rp
    have hr := Nat.mul_le_mul_left r (show 1 ≤ h by omega)
    dsimp only [h] at hr
    change m ≤ 2*(m/r)*r
    nlinarith only [identity,rem,hr]
  obtain ⟨b,bound⟩ := stability f s bigm
  let B := (s.powersetCard 3).filter (fun e => f e≠b)
  change m*B.card  ≤  1200*(bad f s).card at bound
  have minority : B.card ≤ 1200*C*m := by
    have raw : m*B.card ≤ m*(1200*C*m) := by
      change (bad f s).card ≤ C*m^2 at defect
      nlinarith only [bound,Nat.mul_le_mul_left 1200 defect]
    exact Nat.le_of_mul_le_mul_left raw pos
  obtain ⟨w,ws,wc,sv⟩ := sample_triples B (filter_subset _ _) (show 3 ≤ h by omega) hm
  let A := B.filter (fun e => e⊆w)
  change A.card*m.choose 3  ≤  B.card*h.choose 3 at sv
  have weight := scaling_choose_three (show 3 ≤ h by omega) fit
  have small : A.card*r^3 ≤ B.card := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show 3 ≤ h by omega))
    nlinarith only [sv,Nat.mul_le_mul_left A.card weight]
  have abs : 2*A.card ≤ h := by
    have q1 := Nat.mul_le_mul_left (1200*C) high
    have q2 := Nat.mul_le_mul_right (h*r) limit
    have z : (2*A.card)*r^3  ≤  h*r^3 := by nlinarith only [small,minority,q1,q2]
    exact Nat.le_of_mul_le_mul_right z (pow_pos rp _)
  have subA : A⊆w.powersetCard 3 := by
    intro e ea
    obtain ⟨eb,ew⟩ := mem_filter.mp ea
    exact mem_powersetCard.mpr ⟨ew,(mem_powersetCard.mp (mem_filter.mp eb).1).2⟩
  obtain ⟨u,uw,cost,clean⟩ := avoid A subA
  refine ⟨u,uw.trans ws,?_,b,?_⟩
  · change h/2 ≤ u.card;omega
  · intro e eu ec
    by_contra diff
    exact clean e (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(eu.trans uw).trans ws,ec⟩,diff⟩,eu.trans uw⟩) eu


private def painted (P : Finset (Finset V)) (e : Finset V) : Fin 4 := if e∈P then 1 else 0

/-- On a matching of exceptional triples, a four-set witnesses a conflict
exactly when it contains one selected triple. -/
private theorem conflict_iff {s : Finset V} (P : Finset (Finset V))
    (all : ∀ e∈P, e⊆s ∧ e.card=3)
    (dis : ∀ e∈P, ∀ t∈P, e≠t → Disjoint e t) {z : Finset V} (zc : z.card=4) :
    discord (painted P) z ↔ ∃ e∈P, e⊆z := by
  constructor
  · rintro ⟨e,ez,_,t,tz,_,d⟩
    by_cases ep : e∈P
    · exact ⟨e,ep,ez⟩
    · by_cases tp : t∈P
      · exact ⟨t,tp,tz⟩
      · exact (d (by simp [painted,ep,tp])).elim
  · rintro ⟨e,ep,ez⟩
    have ec := (all e ep).2
    let Z := z.powersetCard 3
    have cap : Z.card=4 := by simp only [Z,card_powersetCard,zc];decide
    have alt : ∃ t∈Z,t≠e := by
      by_contra! h
      have sub : Z⊆{e} := fun t ht => mem_singleton.mpr (h t ht)
      have v := card_le_card sub;simp only [card_singleton] at v;omega
    obtain ⟨t,tm,ne⟩ := alt
    obtain ⟨tz,tc⟩ := mem_powersetCard.mp tm
    have nt : t∉P := by
      intro tp
      have l := card_le_card (union_subset ez tz)
      rw [card_union_of_disjoint (dis e ep t tp ne.symm),ec,tc,zc] at l;omega
    exact ⟨e,ez,ec,t,tz,tc,by simp [painted,ep,nt]⟩

/-- For disjoint exceptional triples, the discordant four-set count is
exactly |P| (m−3). In particular a linear number of local exceptions produces
quadratically many discordant four-sets. -/
theorem matching_count {s : Finset V} (P : Finset (Finset V))
    (all : ∀ e∈P, e⊆s ∧ e.card=3) (dis : ∀ e∈P, ∀ t∈P, e≠t → Disjoint e t) :
    (bad (painted P) s).card=P.card*(s.card-3) := by
  classical
  let ext (e : Finset V) := (s \ e).image (fun w => insert w e)
  have equiv : bad (painted P) s=P.biUnion ext := by
    ext z
    constructor
    · intro hz
      obtain ⟨sz,d⟩ := mem_filter.mp hz
      obtain ⟨zs,zc⟩ := mem_powersetCard.mp sz
      obtain ⟨e,ep,ez⟩ := (conflict_iff P all dis zc).mp d
      have size : (z \ e).card=1 := by rw [card_sdiff_of_subset ez,zc,(all e ep).2]
      obtain ⟨w,eq⟩ := card_eq_one.mp size
      have whe : w∈z \ e := by simp [eq]
      refine mem_biUnion.mpr ⟨e,ep,mem_image.mpr ⟨w,mem_sdiff.mpr ⟨zs (mem_sdiff.mp whe).1,(mem_sdiff.mp whe).2⟩,?_⟩⟩
      have ze : z=(z \ e)∪e := (sdiff_union_of_subset ez).symm
      rw [ze,eq,singleton_union]
    · intro hz
      obtain ⟨e,ep,wz⟩ := mem_biUnion.mp hz
      obtain ⟨w,hm,rfl⟩ := mem_image.mp wz
      obtain ⟨ws,we⟩ := mem_sdiff.mp hm
      obtain ⟨es,ec⟩ := all e ep
      have four : (insert w e).card=4 := by rw [card_insert_of_notMem we,ec]
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset ws es,four⟩,
        (conflict_iff P all dis four).mpr ⟨e,ep,subset_insert _ _⟩⟩
  have unq {e t : Finset V} (ep : e∈P) (tp : t∈P) (ne : e≠t) : Disjoint (ext e) (ext t) := by
    apply disjoint_left.mpr
    intro z ez tz
    obtain ⟨w,hw,zw⟩ := mem_image.mp ez
    obtain ⟨v,hv,zv⟩ := mem_image.mp tz
    have se : e⊆z := zw ▸ subset_insert _ _
    have st : t⊆z := zv ▸ subset_insert _ _
    have l := card_le_card (union_subset se st)
    rw [card_union_of_disjoint (dis e ep t tp ne),(all e ep).2,(all t tp).2,←zw,
      card_insert_of_notMem (mem_sdiff.mp hw).2,(all e ep).2] at l
    omega
  have size (e : Finset V) (ep : e∈P) : (ext e).card=s.card-3 := by
    change ((s \ e).image (fun v => insert v e)).card=_
    rw [card_image_of_injOn,card_sdiff_of_subset (all e ep).1,(all e ep).2]
    intro x hx y hy eq
    change insert x e = insert y e at eq
    have contain : x∈insert y e := by rw [← eq]; exact mem_insert_self _ _
    exact (mem_insert.mp contain).resolve_right (mem_sdiff.mp hx).2
  rw [equiv,card_biUnion (fun e ep t tp ne => unq ep tp ne),sum_congr rfl size]
  simp


open Filter Combinatorics
/-- Select a linearly large vertex set whose discordant four-sets have
bounded quadratic count. The bound need not be small. -/
def H1 : Prop := ∃ c : ℝ, 0<c ∧ ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
    ∃ m : ℕ, c*n ≤ m ∧ ∀ f : Finset (Fin (hypergraphRamsey 3 n)) → Fin 4,
      ∃ s : Finset (Fin (hypergraphRamsey 3 n)), s.card=m ∧ (bad f s).card ≤ C*m^2

/-- A quadratic bound on discordant four-sets yields a monochromatic subset
at the explicit sampling scale, uniformly in the host. -/
def H2 : Prop := ∀ N C r : ℕ, 0<r → 4800*C ≤ r^2 → ∀ f : Finset (Fin N) → Fin 4,
    ∀ s : Finset (Fin N), 6*r ≤ s.card → (bad f s).card ≤ C*s.card^2 →
      ∃ u⊆s, s.card/r/2  ≤  u.card ∧ ∃ b : Fin 4, ∀ e⊆u, e.card=3 → f e=b

theorem finite_bridge : H2 := fun _ _ _ rp lim f s big d => quadratic_removal f s rp lim big d

/-- A monochromatic host has no discordant four-sets. Thus the quadratic
host selection does not strengthen the original Ramsey comparison. -/
theorem sparse_of_comparison (target : OMA.R_Erdos564_erdos_564_R2.H2) : H1 := by
  classical
  obtain ⟨c,cp,event⟩ := target
  refine ⟨c,cp,0,?_⟩
  filter_upwards [event] with n hn
  obtain ⟨m,sz,hm⟩ := hn
  refine ⟨m,sz,?_⟩
  intro f
  obtain ⟨s,sm,b,mono⟩ := hm f
  have empty : bad f s=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨zs,d⟩ := mem_filter.mp hz
    obtain ⟨sub,_⟩ := mem_powersetCard.mp zs
    obtain ⟨e,ez,ec,t,tz,tc,neq⟩ := d
    exact neq ((mono e (ez.trans sub) ec).trans (mono t (tz.trans sub) tc).symm)
  exact ⟨s,sm,by simp [empty]⟩

theorem main : H1 → H2 → OMA.R_Erdos564_erdos_564_R2.H2 := by
  intro selection bridge
  obtain ⟨c,cp,C,event⟩ := selection
  let r := 4800*C+1
  have rp : 0<r := by dsimp [r];omega
  have lim : 4800*C ≤ r^2 := by dsimp [r];nlinarith [Nat.zero_le C]
  obtain ⟨z,hz⟩ := exists_nat_gt ((6*(r:ℝ))/c)
  have before : (6:ℝ)*r<c*z := by have h := (div_lt_iff₀ cp).mp hz;linarith
  refine ⟨c/(4*r),by positivity,?_⟩
  filter_upwards [event,eventually_ge_atTop z] with n hn zn
  obtain ⟨m,bm,hm⟩ := hn
  have upper : (6:ℝ)*r  ≤  m := before.le.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast zn) cp.le).trans bm)
  have fit : 6*r ≤ m := by exact_mod_cast upper
  let k := m/r/2
  have loss : m ≤ 4*r*k := by
    have first := Nat.mod_add_div m r
    have second := Nat.mod_add_div (m/r) 2
    have rem := Nat.mod_lt m rp
    have rem2 := Nat.mod_lt (m/r) (by decide : 0<2)
    have kpos : 1 ≤ k := by
      apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
      apply (Nat.le_div_iff_mul_le rp).mpr
      omega
    have mul := congrArg (fun a : ℕ => r*a) second
    have bound := Nat.mul_le_mul_left r (show (m/r)%2 ≤ 1 by omega)
    have large := Nat.mul_le_mul_left r kpos
    dsimp only [k] at kpos large ⊢
    nlinarith only [first,rem,mul,bound,large]
  refine ⟨k,?_,?_⟩
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    exact bm.trans (by exact_mod_cast (show m ≤ k*(4*r) by simpa [Nat.mul_comm] using loss))
  · intro f
    obtain ⟨s,sm,ds⟩ := hm f
    obtain ⟨u,_,ku,b,mono⟩ := bridge _ C r rp lim f s (by simpa only [sm] using fit) (by simpa only [sm] using ds)
    rw [sm] at ku
    obtain ⟨T,tu,tc⟩ := exists_subset_card_eq ku
    exact ⟨T,tc,b,fun e et ec => mono e (et.trans tu) ec⟩

end OMA.R_Erdos564_erdos_564_R2_H2_R3

