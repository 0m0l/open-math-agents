import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

/- Credit: Astra 6.3 Medium.
Use the incoming-degree statistic of Das, Islam, Mohapatra and Sen
(arXiv:2609.10003), with cube-root weights instead of a geometric mean.
The local six-cycle and bipartite lemmas are those of UpperTurns from
the imported reduction. Count a light three-path twice when it makes
a certified forward turn. The certification ensures uniqueness at both
ends, so each ordered pair still has capacity two. -/

open Finset SimpleGraph UpperTurns
open scoped Classical
namespace Forward

variable {n : ℕ} {G : SimpleGraph (Fin n)}
abbrev V (n : ℕ) := Fin n

def single (G : SimpleGraph (Fin n)) (v u x : Fin n) : Prop :=
  ∀ z, G.Adj v z → G.Adj z x → z = u

def low (G : SimpleGraph (Fin n)) (t : ℕ) (x u : Fin n) :=
  ∀ z ≠ u, G.Adj x z → (G.neighborFinset u ∩ G.neighborFinset z).card ≤ t

lemma orient (hf : (cycleGraph 6).Free G) {t : ℕ} (ht : 4 ≤ t)
    (r : ∀ v z, G.Adj z v → (G.neighborFinset v ∩ G.neighborFinset z).card < t) :
    ∃ O : Fin n → Fin n → Prop, (∀ x u, G.Adj x u → (O x u ↔ ¬ O u x)) ∧
      ∀ x u, G.Adj x u → O x u → low G t x u := by
  have both {x u} (a : G.Adj x u) : low G t x u ∨ low G t u x := by
    by_contra! h
    obtain ⟨l,k⟩ := h
    unfold low at l k
    push Not at l k
    obtain ⟨z,zu,xz,sz⟩ := l
    obtain ⟨w,wx,uw,sw⟩ := k
    have zw : z ≠ w := by rintro rfl; have := r u z uw.symm; omega
    obtain ⟨p,m,pn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x,w} : Finset (Fin n)).card < _ from lt_of_le_of_lt
        ((card_insert_le _ _).trans (by rw [card_singleton];omega)) sz)
    obtain ⟨q,l,qn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({u,z,p} : Finset (Fin n)).card < _ from lt_of_le_of_lt
        ((card_insert_le _ _).trans (by have := card_insert_le z ({p} : Finset (Fin n)); rw [card_singleton] at this;omega)) sw)
    simp only [mem_inter,mem_neighborFinset] at m l
    simp only [mem_insert,mem_singleton,not_or] at pn qn
    exact no_six hf (x:=x) (a:=z) (b:=p) (y:=u) (c:=w) (d:=q)
      (by
        have := a.ne
        have := xz.ne
        have := uw.ne
        have := m.1.ne
        have := m.2.ne
        have := l.1.ne
        have := l.2.ne
        simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
        grind) xz m.2 m.1.symm uw l.2 l.1.symm
  refine ⟨fun x u => low G t x u ∧ (¬low G t u x ∨ x < u),?_,fun _ _ _ m => m.1⟩
  intro x u a
  have := both a
  have := a.ne
  grind


noncomputable def num (T B : Fin n → Fin n → Finset (Fin n)) (u v : Fin n) :=
  (T v u).card + (B v u).card

lemma capacity (hf : (cycleGraph 6).Free G)
    (T B : Fin n → Fin n → Finset (Fin n))
    (safe : ∀ {v u x}, x ∈ T v u → G.Adj u x ∧ x ≠ v ∧ ¬G.Adj v x)
    (light : ∀ {v u x}, x ∈ T v u → (G.neighborFinset v ∩ G.neighborFinset x).card ≤ 2)
    (extra : ∀ {v u x}, G.Adj u v → x ∈ B v u → x ∈ T v u ∧ single G v u x ∧
      ∀ y ∈ T u v, single G u v y ∧ y ∉ B u v) :
    ∑ d : G.Dart, num T B d.fst d.snd * num T B d.snd d.fst ≤ 2*n^2 := by
  let w (u v x : Fin n) := (if x ∈ T v u then 1 else 0 : ℕ) + if x ∈ B v u then 1 else 0
  have wt (u v) : num T B u v = ∑ x, w u v x := by
    unfold num w
    rw [sum_add_distrib]
    simp
  have inner (x y : Fin n) :
      (∑ d : G.Dart, w d.fst d.snd x * w d.snd d.fst y) ≤ 2 := by
    let A := univ.filter (fun d : G.Dart => x ∈ T d.snd d.fst ∧ y ∈ T d.fst d.snd)
    have get {d : G.Dart} (h : d ∈ A) := (mem_filter.mp h).2
    have prop {d e : G.Dart} (p : d ∈ A) (q : e ∈ A) : d.fst=e.fst ∨ d.snd=e.snd :=
      middle_fork hf d.adj e.adj (safe (get p).1) (safe (get p).2) (safe (get q).1) (safe (get q).2)
    have restrict : (∑ d : G.Dart, w d.fst d.snd x * w d.snd d.fst y) =
        ∑ d ∈ A, w d.fst d.snd x * w d.snd d.fst y := by
      symm
      apply sum_subset (subset_univ _)
      intro d _ bad
      by_cases t : x ∈ T d.snd d.fst
      · have e : y ∉ T d.fst d.snd := fun h => bad (mem_filter.mpr ⟨mem_univ _,t,h⟩)
        have b : y ∉ B d.fst d.snd := fun h => e (extra d.adj.symm h).1
        simp [w,e,b]
      · have b : x ∉ B d.snd d.fst := fun h => t (extra d.adj h).1
        simp [w,t,b]
    rw [restrict]
    by_cases one : ∃ d ∈ A, single G d.snd d.fst x ∧ single G d.fst d.snd y
    · obtain ⟨d,a,s,t⟩ := one
      have eq : A = {d} := by
        apply eq_singleton_iff_unique_mem.mpr
        refine ⟨a,?_⟩
        intro e b
        rcases prop b a with p|p
        · have h := t _ (p ▸ e.adj) (safe (get b).2).1
          ext1; exact Prod.ext (by assumption) (by assumption)
        · have h := s _ (p ▸ e.adj.symm) (safe (get b).1).1
          ext1; exact Prod.ext (by assumption) (by assumption)
      rw [eq,sum_singleton]
      have l := (get a).1
      have r := (get a).2
      by_cases b : x ∈ B d.snd d.fst
      · simp [w,l,r,b,((extra d.adj b).2.2 _ r).2]
      simp [w,l,r,b]; split <;> decide
    have e (d : G.Dart) (a : d ∈ A) : w d.fst d.snd x * w d.snd d.fst y = 1 := by
      obtain ⟨l,r⟩ := get a
      have b : x ∉ B d.snd d.fst := by
        intro h
        obtain ⟨_,s,t⟩ := extra d.adj h
        exact one ⟨d,a,s,(t _ r).1⟩
      have c : y ∉ B d.fst d.snd := by
        intro h
        obtain ⟨_,s,t⟩ := extra d.adj.symm h
        exact one ⟨d,a,(t _ l).1,s⟩
      simp [w,l,r,b,c]
    rw [sum_congr rfl e,sum_const,smul_eq_mul,mul_one]
    by_cases an : A.Nonempty
    · obtain ⟨r,hr⟩ := an
      rcases one_coordinate (fun d : A => d.val.fst) (fun d : A => d.val.snd)
        (fun d e => prop d.prop e.prop) with ha|hb
      · apply le_trans _ (light (get hr).2)
        apply card_le_card_of_injOn (fun d : G.Dart => d.snd)
        · intro d a
          have f : d.fst = r.fst := ha ⟨d,a⟩ ⟨r,hr⟩
          exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (f ▸ d.adj),
            (G.mem_neighborFinset _ _).mpr (safe (get a).2).1.symm⟩
        · intro d a e b h
          have f : d.fst = e.fst := ha ⟨d,a⟩ ⟨e,b⟩
          ext1; exact Prod.ext (by assumption) (by assumption)
      · apply le_trans _ (light (get hr).1)
        apply card_le_card_of_injOn (fun d : G.Dart => d.fst)
        · intro d a
          have f : d.snd = r.snd := hb ⟨d,a⟩ ⟨r,hr⟩
          exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (f ▸ d.adj.symm),
            (G.mem_neighborFinset _ _).mpr (safe (get a).1).1.symm⟩
        · intro d a e b h
          have f : d.snd = e.snd := hb ⟨d,a⟩ ⟨e,b⟩
          ext1; exact Prod.ext (by assumption) (by assumption)
    simp [not_nonempty_iff_eq_empty.mp an]
  simp_rw [wt,sum_mul,mul_sum]
  rw [sum_comm]
  have step (x : Fin n) (_ : x ∈ univ) := sum_le_sum (s:=univ) (fun y _ => inner x y)
  apply le_trans _ (le_of_eq (show (∑ _x : Fin n, ∑ _y : Fin n, (2:ℕ)) = 2*n^2 by simp;ring))
  apply sum_le_sum
  intro x m
  rw [sum_comm]
  exact step x m


abbrev OrderOn (n : ℕ) := Fin n → Fin n → Prop
variable (G : SimpleGraph (Fin n)) (O : OrderOn n)

noncomputable def incoming (u : Fin n) := (G.neighborFinset u).filter fun x => O x u
noncomputable def bad (x u : Fin n) :=
  (G.neighborFinset u).filter fun v => v ≠ x ∧ ¬G.Adj x v ∧
    ∃ z, z ≠ u ∧ G.Adj x z ∧ G.Adj z v
noncomputable def skip (u v : Fin n) :=
  ((incoming G O u).filter fun x => v ∈ bad G x u).card

variable {G O} {t : ℕ}

lemma bad_bound (hf : (cycleGraph 6).Free G) (ht : 4 ≤ t)
    (lim : ∀ x u, G.Adj x u → O x u → low G t x u)
    {x u} (a : G.Adj x u) (p : O x u) : (bad G x u).card ≤ t-1 :=
  by
    apply le_trans _ ((ambiguous_local (K:=t) hf a (lim x u a p)).trans (show max 1 (t-1) ≤ t-1 by omega))
    apply card_le_card
    intro v m
    unfold bad at m
    simp only [mem_filter] at m ⊢
    exact m

lemma skip_sum (hf : (cycleGraph 6).Free G) (ht : 4 ≤ t)
    (lim : ∀ x u, G.Adj x u → O x u → low G t x u) (u : Fin n) :
    (∑ v ∈ G.neighborFinset u, skip G O u v) ≤ G.degree u * (t-1) := by
  unfold skip
  simp only [card_filter]
  rw [sum_comm]
  have b (x) (m : x ∈ incoming G O u) :
      (∑ v ∈ G.neighborFinset u, if v ∈ bad G x u then 1 else 0 : ℕ) ≤ t-1 := by
    obtain ⟨w,o⟩ := mem_filter.mp m
    rw [←card_filter]
    apply le_trans _ (bad_bound hf ht lim ((G.mem_neighborFinset _ _).mp w).symm o)
    exact card_le_card (fun _ a => (mem_filter.mp a).2)
  apply (sum_le_sum b).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (G.card_neighborFinset_eq_degree u).le)

lemma score (hf : (cycleGraph 6).Free G) (ht : 4 ≤ t)
    (r : ∀ v z, G.Adj z v → (G.neighborFinset v ∩ G.neighborFinset z).card < t)
    (o : ∀ x u, G.Adj x u → (O x u ↔ ¬ O u x))
    (lim : ∀ x u, G.Adj x u → O x u → low G t x u) :
    ∃ A : Fin n → Fin n → ℕ,
      (∑ d : G.Dart, A d.fst d.snd * A d.snd d.fst ≤ 2*n^2) ∧
      ∀ u v, G.Adj u v → O u v →
        G.degree u + (incoming G O u).card ≤ A u v + 2*(t+1) + skip G O u v ∧
        G.degree v ≤ A v u + 2*t := by
  obtain ⟨W,safe,light,size⟩ := light_turns hf (t-1) (fun v z a => Nat.le_sub_one_of_lt (r v z a))
  let T (v u) := (W v u).filter fun x => O v u → single G v u x
  let B (v u) := (T v u).filter fun x => O u v ∧ O x u ∧ single G v u x
  refine ⟨num T B,capacity hf T B (fun m => safe (mem_filter.mp m).1)
    (fun m => light (mem_filter.mp m).1) ?_,?_⟩
  · intro v u x a b
    obtain ⟨m,p,_,z⟩ := mem_filter.mp b
    exact ⟨m,z,fun y w => ⟨(mem_filter.mp w).2 p,fun k =>
      (o u v a).mp p (mem_filter.mp k).2.1⟩⟩
  intro u v a p
  have g := size v u a.symm
  have f := size u v a
  have eq : T v u = W v u := by ext; simp [T,(o u v a).mp p]
  have cover : incoming G O u ⊆
      B v u ∪ ((G.neighborFinset u) \ W v u) ∪ ((incoming G O u).filter fun x => v ∈ bad G x u) := by
    intro x m
    obtain ⟨w,hx⟩ := mem_filter.mp m
    by_cases l : x ∈ W v u
    · by_cases z : single G v u x
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨eq.symm ▸ l,p,hx,z⟩))
      unfold single at z
      push Not at z
      obtain ⟨z,vz,zx,zu⟩ := z
      obtain ⟨_,ne,na⟩ := safe l
      exact mem_union_right _ (mem_filter.mpr ⟨m,mem_filter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr a,Ne.symm ne,fun b => na b.symm,z,zu,zx.symm,vz.symm⟩⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨w,l⟩))
  have sub : W v u ⊆ G.neighborFinset u := fun _ m => (G.mem_neighborFinset _ _).mpr (safe m).1
  have b := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_sdiff_of_subset sub,G.card_neighborFinset_eq_degree] at b
  have c : W u v ⊆ T u v ∪ bad G u v := by
    intro y m
    by_cases z : single G u v y
    · exact mem_union_left _ (mem_filter.mpr ⟨m,fun _ => z⟩)
    unfold single at z
    push Not at z
    obtain ⟨z,uz,zy,zv⟩ := z
    obtain ⟨vy,ne,na⟩ := safe m
    exact mem_union_right _ (mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr vy,ne,na,z,zv,uz,zy⟩)
  have e := (card_le_card c).trans (card_union_le _ _)
  have l := bad_bound hf ht lim a p
  unfold num skip
  rw [eq]
  omega


noncomputable def outgoing (G : SimpleGraph (Fin n)) (O : OrderOn n) (u : Fin n) :=
  (G.neighborFinset u).filter (O u)

lemma split_degree (o : ∀ x u, G.Adj x u → (O x u ↔ ¬ O u x)) (u : Fin n) :
    (outgoing G O u).card + (incoming G O u).card = G.degree u := by
  have e : incoming G O u = (G.neighborFinset u).filter (fun x => ¬ O u x) := by
    apply filter_congr
    intro x m
    exact o _ _ ((G.mem_neighborFinset _ _).mp m).symm
  rw [e,←G.card_neighborFinset_eq_degree]
  exact card_filter_add_card_filter_not _

noncomputable def share (i l : ℕ) := (min i l:ℕ)/(l:ℝ)

noncomputable def gain (G : SimpleGraph (Fin n)) (O : OrderOn n) (u v : Fin n) :=
  if O u v then share (incoming G O u).card (outgoing G O u).card else 0

noncomputable def weight (h : ℝ) := 7937/10000 + (11486/100000)*h
noncomputable def rate (G : SimpleGraph (Fin n)) (O : OrderOn n) (u v : Fin n) :=
  if O u v then weight (gain G O u v) else 1

noncomputable def cost (G : SimpleGraph (Fin n)) (O : OrderOn n) (t : ℕ) (u v : Fin n) :=
  (2*((t:ℝ)+1) + skip G O u v) / G.degree u

noncomputable def adjusted (G : SimpleGraph (Fin n)) (O : OrderOn n) (t : ℕ) (u v : Fin n) :=
  max 0 (rate G O u v - cost G O t u v)

lemma share_info (i l : ℕ) : 0 ≤ share i l ∧ share i l ≤ 1 ∧
    share i l * (l:ℝ) = (min i l:ℕ) ∧ share i l * ((l:ℝ)+i) ≤ 2*(i:ℝ) := by
  by_cases h : l = 0
  · simp [h,share]
  have p : (0:ℝ) < l := by positivity
  have v : share i l ≤ 1 := (div_le_iff₀ p).mpr (by rw [one_mul];exact_mod_cast min_le_right i l)
  have e : share i l * (l:ℝ) = (min i l:ℕ) := div_mul_cancel₀ _ p.ne'
  refine ⟨by unfold share; positivity,v,e,?_⟩
  rw [mul_add,e]
  have t : ((min i l:ℕ):ℝ) ≤ i := by exact_mod_cast min_le_left i l
  linarith [mul_le_mul_of_nonneg_right v (show (0:ℝ) ≤ i by positivity)]

lemma chord {h : ℝ} (p : 0 ≤ h) (q : h ≤ 1) :
    (weight h)^3 ≤ 1/2 + h/4 ∧ 0 ≤ weight h ∧ weight h ≤ 1 ∧ 1/2 ≤ (weight h)^2 := by
  unfold weight
  have a := mul_nonneg p (sub_nonneg.mpr q)
  have b := mul_nonneg p a
  refine ⟨?_,by linarith,by linarith,?_⟩
  · linarith only [p,q,a,b]
  · nlinarith only [p,sq_nonneg h]

lemma loss_cube (x d y a : ℝ) (dp : 0 < d) (yp : 0 ≤ y) (ap : 0 ≤ a)
    (xp : 0 ≤ x) (xq : 1/2 ≤ x^2) (up : d*x^3 ≤ a/2+y/2) :
    d*(max 0 (x-y/d))^3 ≤ a/2 := by
  rcases le_total (x-y/d) 0 with l|l
  · rw [max_eq_left l,zero_pow (by decide : 3 ≠ 0),mul_zero];positivity
  rw [max_eq_right l]
  let z := x-y/d
  have zp : 0 ≤ z := l
  have e : d*(x-z) = y := by unfold z;rw [sub_sub_cancel,mul_div_cancel₀ _ dp.ne']
  have v : 1/2 ≤ x^2+x*z+z^2 := by linarith [mul_nonneg xp zp,sq_nonneg z]
  change d*z^3 ≤ _
  have s : d*x^3-d*z^3 = y*(x^2+x*z+z^2) := by rw [←e];ring
  linarith only [up,s,mul_le_mul_of_nonneg_left v yp]

lemma outgoing_score (o : ∀ x u, G.Adj x u → (O x u ↔ ¬ O u x))
    {u v : Fin n} (a : G.Adj u v) (p : O u v) (A : Fin n → Fin n → ℕ)
    (l : G.degree u + (incoming G O u).card ≤ A u v + 2*(t+1) + skip G O u v)
    (r : G.degree v ≤ A v u + 2*t) :
    (G.degree u:ℝ)*(adjusted G O t u v)^3 ≤ (A u v:ℝ)/2 ∧
    (G.degree v:ℝ)*(adjusted G O t v u)^3 ≤ A v u := by
  have pos : (0:ℝ)<G.degree u := by exact_mod_cast (G.degree_pos_iff_exists_adj u).mpr ⟨v,a⟩
  have pos' : (0:ℝ)<G.degree v := by exact_mod_cast (G.degree_pos_iff_exists_adj v).mpr ⟨u,a.symm⟩
  have e : (G.degree u:ℝ) = (outgoing G O u).card + ((incoming G O u).card:ℝ) :=
    by exact_mod_cast (split_degree o u).symm
  obtain ⟨hp,hq,_,info⟩ := share_info (incoming G O u).card (outgoing G O u).card
  obtain ⟨d,f,_,g⟩ := chord hp hq
  rw [←e] at info
  unfold adjusted cost rate gain
  rw [if_pos p,if_pos p,if_neg ((o _ _ a).mp p)]
  constructor
  · apply loss_cube _ _ _ _ pos (by positivity) (by positivity) f g
    have k : (G.degree u:ℝ) + (incoming G O u).card ≤ (A u v:ℝ) + 2*((t:ℝ)+1) + skip G O u v :=
      by exact_mod_cast l
    linarith only [mul_le_mul_of_nonneg_left d pos.le,k,info]
  · have k : (G.degree v:ℝ) ≤ (A v u:ℝ) + 2*t := by exact_mod_cast r
    let c := 2*((t:ℝ)+1) + skip G O v u
    have cp : 0 ≤ c := by unfold c; positivity
    have up : (G.degree v:ℝ) ≤ A v u + c := by unfold c; linarith [Nat.cast_nonneg (α:=ℝ) (skip G O v u)]
    change (G.degree v:ℝ)*(max 0 (1-c/(G.degree v:ℝ)))^3 ≤ _
    rcases le_total (1-c/(G.degree v:ℝ)) 0 with f|f
    · rw [max_eq_left f,zero_pow (by decide : 3 ≠ 0),mul_zero];positivity
    rw [max_eq_right f]
    have b : 1-c/(G.degree v:ℝ) ≤ 1 := sub_le_self _ (div_nonneg cp pos'.le)
    have l := pow_le_of_le_one f b (by decide : (3:ℕ) ≠ 0)
    apply (mul_le_mul_of_nonneg_left l pos'.le).trans
    rw [mul_sub,mul_one,mul_div_cancel₀ _ pos'.ne']
    linarith only [up]


lemma point_cost {u v : Fin n} :
    0 ≤ cost G O t u v := by unfold cost; positivity

lemma cost_sum (hf : (cycleGraph 6).Free G) (ht : 4 ≤ t)
    (lim : ∀ x u, G.Adj x u → O x u → low G t x u) :
    (∑ d : G.Dart, cost G O t d.fst d.snd) ≤ (3*(t:ℝ)+1)*n := by
  rw [sum_darts_by_neighbors G (cost G O t)]
  have row (u : Fin n) (_ : u ∈ univ) :
      (∑ v ∈ G.neighborFinset u, cost G O t u v) ≤ 3*(t:ℝ)+1 := by
    unfold cost
    rw [←sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,G.card_neighborFinset_eq_degree]
    by_cases z : G.degree u = 0
    · rw [z,Nat.cast_zero,div_zero]; positivity
    apply (div_le_iff₀ (show (0:ℝ)<G.degree u by positivity)).mpr
    have e : (∑ v ∈ G.neighborFinset u, (skip G O u v:ℝ)) ≤
        (G.degree u:ℝ)*((t-1:ℕ):ℝ) := by exact_mod_cast skip_sum hf ht lim u
    rw [Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one] at e
    linarith
  exact (sum_le_sum row).trans (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm])

lemma pair_lower {u v : Fin n} (o : ∀ x u, G.Adj x u → (O x u ↔ ¬ O u x))
    (a : G.Adj u v) (p : O u v) :
    weight (gain G O u v + gain G O v u) ≤
      adjusted G O t u v * adjusted G O t v u + cost G O t u v + cost G O t v u := by
  have e := (o u v a).mp p
  have l : rate G O u v ≤ adjusted G O t u v + cost G O t u v :=
    sub_le_iff_le_add.mp (le_max_right _ _)
  have r : rate G O v u ≤ adjusted G O t v u + cost G O t v u :=
    sub_le_iff_le_add.mp (le_max_right _ _)
  have u1 : adjusted G O t u v ≤ 1 := by
    obtain ⟨s,h,_⟩ := share_info (incoming G O u).card (outgoing G O u).card
    apply max_le (by norm_num)
    apply (sub_le_self _ point_cost).trans
    unfold rate gain
    rw [if_pos p,if_pos p]
    exact (chord s h).2.2.1
  have sub := mul_le_mul_of_nonneg_left r
    (show 0 ≤ adjusted G O t u v from le_max_left _ _)
  have le := mul_le_mul_of_nonneg_right u1 (show 0 ≤ cost G O t v u from point_cost)
  simp only [rate,if_pos p,if_neg e] at l sub
  have z : gain G O v u = 0 := if_neg e
  rw [z,add_zero]
  linarith only [le,l,sub]

lemma total (hf : (cycleGraph 6).Free G) (ht : 4 ≤ t)
    (r : ∀ v z, G.Adj z v → (G.neighborFinset v ∩ G.neighborFinset z).card < t)
    (o : ∀ x u, G.Adj x u → (O x u ↔ ¬ O u x))
    (lim : ∀ x u, G.Adj x u → O x u → low G t x u) :
    (7937/10000:ℝ)*(2*G.edgeFinset.card) + (11486/100000:ℝ)*2*
      (∑ d : G.Dart, gain G O d.fst d.snd) ≤
      (n:ℝ)^(4/3:ℝ) + 2*((3*(t:ℝ)+1)*n) := by
  obtain ⟨A,cap,bd⟩ := score hf ht r o lim
  let R (d : G.Dart) := adjusted G O t d.fst d.snd
  have upp {u v} (a : G.Adj u v) (p : O u v) :
      ((G.degree u:ℝ)*(adjusted G O t u v)^3)*((G.degree v:ℝ)*(adjusted G O t v u)^3)
      ≤ (A u v:ℝ)*A v u/2 := by
    obtain ⟨l,k⟩ := outgoing_score o a p A (bd _ _ a p).1 (bd _ _ a p).2
    rw [mul_div_right_comm]
    exact mul_le_mul l k (by unfold adjusted; positivity) (by positivity)
  have ub (d : G.Dart) (_ : d ∈ univ) :
      ((G.degree d.fst:ℝ)*R d^3)*((G.degree d.snd:ℝ)*R d.symm^3) ≤
      (A d.fst d.snd:ℝ)*(A d.snd d.fst:ℝ)/2 := by
    by_cases p : O d.fst d.snd
    · exact upp d.adj p
    rw [mul_comm, mul_comm (A d.fst d.snd:ℝ)]
    exact upp d.adj.symm ((o _ _ d.adj.symm).mpr p)
  have x := sum_le_sum ub
  rw [←sum_div] at x
  have z : (∑ d : G.Dart, (A d.fst d.snd:ℝ)*(A d.snd d.fst:ℝ)) ≤ 2*(n:ℝ)^2 :=
    by exact_mod_cast cap
  have y := weighted_nonneg R (fun _ => le_max_left _ _) (by norm_num : (0:ℝ)<1)
    (x.trans (by linarith only [z]))
  have lb (d : G.Dart) (_ : d ∈ univ) :
      weight (gain G O d.fst d.snd + gain G O d.symm.fst d.symm.snd) ≤
        R d*R d.symm + cost G O t d.fst d.snd + cost G O t d.symm.fst d.symm.snd := by
    by_cases p : O d.fst d.snd
    · exact pair_lower o d.adj p
    rw [add_comm (gain _ _ _ _),mul_comm,add_right_comm]
    exact pair_lower o d.adj.symm ((o _ _ d.adj.symm).mpr p)
  have flip (f : Fin n → Fin n → ℝ) :
      (∑ d : G.Dart, f d.symm.fst d.symm.snd) = ∑ d : G.Dart, f d.fst d.snd :=
    Equiv.sum_comp ((Dart.symm_involutive (G := G)).toPerm _) (fun d : G.Dart => f d.fst d.snd)
  have q := sum_le_sum lb
  unfold weight at q
  rw [sum_add_distrib,sum_const,card_univ,G.dart_card_eq_twice_card_edges,nsmul_eq_mul,
    ←mul_sum,sum_add_distrib,flip,sum_add_distrib,sum_add_distrib,flip] at q
  push_cast at q
  linarith only [q,y,cost_sum hf ht lim]


lemma small_bipartite {H : SimpleGraph (Fin n)} (hf : (cycleGraph 6).Free H)
    (L : Finset (Fin n)) (h : H.IsBipartiteWith (L : Set (Fin n)) (↑(Lᶜ) : Set (Fin n))) :
    2 * (H.edgeFinset.card:ℝ) ≤ (n:ℝ)^(4/3:ℝ) + 4*n := by
  have x := bipartite_rectangle hf h
  rw [Fintype.card_fin] at x
  have sm : 4*(L.card*Lᶜ.card) ≤ n^2 := by
    have e : L.card + Lᶜ.card = n := by simp
    have q := four_mul_le_sq_add L.card Lᶜ.card
    rwa [e,mul_assoc] at q
  have q : (2*(H.edgeFinset.card-2*n))^3 ≤ n^4 := by
    calc
      _ ≤ 8 * (2*(L.card*Lᶜ.card)^2) := by rw [mul_pow];exact Nat.mul_le_mul_left _ x
      _ = (4*(L.card*Lᶜ.card))^2 := by ring
      _ ≤ (n^2)^2 := Nat.pow_le_pow_left sm 2
      _ = _ := by ring
  have w : (2:ℝ)*((H.edgeFinset.card-2*n:ℕ):ℝ) ≤ (n:ℝ)^(4/3:ℝ) := by
    by_contra! gt
    have k := pow_lt_pow_left₀ gt (by positivity) (by decide : 3≠0)
    rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n)] at k
    norm_num at k
    have u : ((2:ℝ)*((H.edgeFinset.card-2*n:ℕ):ℝ))^3 ≤ (n:ℝ)^4 := by exact_mod_cast q
    linarith
  have add : (H.edgeFinset.card:ℝ) ≤ ((H.edgeFinset.card-2*n:ℕ):ℝ) + 2*n := by
    exact_mod_cast (by omega : H.edgeFinset.card ≤ H.edgeFinset.card-2*n + 2*n)
  linarith

lemma cut (hf : (cycleGraph 6).Free G)
    (o : ∀ x u, G.Adj x u → (O x u ↔ ¬ O u x)) :
    2*(G.edgeFinset.card:ℝ) ≤ 2*(∑ d : G.Dart, gain G O d.fst d.snd) +
      (n:ℝ)^(4/3:ℝ) + 4*n := by
  let L := univ.filter fun u => (incoming G O u).card ≤ (outgoing G O u).card
  let H := G.between (↑L : Set (Fin n)) (↑(Lᶜ) : Set (Fin n))
  let : DecidableRel H.Adj := fun x y => Classical.propDecidable (H.Adj x y)
  have sub : H ≤ G := between_le
  have hf' : (cycleGraph 6).Free H := fun e => hf (e.mono_right sub)
  have bip : H.IsBipartiteWith (↑L : Set (Fin n)) (↑(Lᶜ) : Set (Fin n)) :=
    between_isBipartiteWith (by rw [coe_compl]; exact disjoint_compl_right)
  have bound := small_bipartite hf' L bip
  let C (u v) : ℝ := if (if u ∈ L then O v u else O u v) then 1 else 0
  let X (u v) : ℝ := if H.Adj u v then 1 else 0
  have wt (u v) (a : G.Adj u v) : 1 ≤ C u v + C v u + X u v := by
    have e : H.Adj u v ↔ (u ∈ L ∧ v ∉ L ∨ u ∉ L ∧ v ∈ L) := by
      simp [H,between_adj,a]
    have p := o u v a
    unfold C X
    split_ifs <;> norm_num
    all_goals grind
  have same (u : Fin n) : (∑ v ∈ G.neighborFinset u, C u v) =
      ∑ v ∈ G.neighborFinset u, gain G O u v := by
    have l := (share_info (incoming G O u).card (outgoing G O u).card).2.2.1
    unfold gain
    conv_rhs => rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    change _ = share (incoming G O u).card (outgoing G O u).card * ((outgoing G O u).card:ℝ)
    rw [l]
    by_cases h : u ∈ L
    · rw [min_eq_left (mem_filter.mp h).2]
      simp only [C,if_pos h,incoming,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    have e : (outgoing G O u).card ≤ (incoming G O u).card :=
      le_of_not_ge (fun f => h (mem_filter.mpr ⟨mem_univ _,f⟩))
    rw [min_eq_right e]
    simp only [C,if_neg h,outgoing,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  have eq : (∑ d : G.Dart, C d.fst d.snd) = ∑ d : G.Dart, gain G O d.fst d.snd := by
    rw [sum_darts_by_neighbors,sum_darts_by_neighbors G (gain G O)]
    exact sum_congr rfl (fun u _ => same u)
  have rev : (∑ d : G.Dart, C d.snd d.fst) = ∑ d : G.Dart, C d.fst d.snd :=
    Equiv.sum_comp ((Dart.symm_involutive (G := G)).toPerm _) (fun d : G.Dart => C d.fst d.snd)
  have x : (∑ d : G.Dart, X d.fst d.snd) = 2*(H.edgeFinset.card:ℝ) := by
    rw [sum_darts_by_neighbors G X,←Nat.cast_ofNat (R:=ℝ) (n:=2),←Nat.cast_mul,
      ← H.sum_degrees_eq_twice_card_edges,Nat.cast_sum]
    apply sum_congr rfl
    intro u _
    have e : (G.neighborFinset u).filter (H.Adj u) = H.neighborFinset u := by
      ext v
      simp only [mem_filter,mem_neighborFinset]
      exact and_iff_right_of_imp (fun p => sub p)
    unfold X
    rw [←sum_filter,e,sum_const,nsmul_eq_mul,mul_one,H.card_neighborFinset_eq_degree]
  have w := sum_le_sum (s:=univ) (fun (d : G.Dart) _ => wt _ _ d.adj)
  rw [sum_const,card_univ,G.dart_card_eq_twice_card_edges,nsmul_eq_mul,mul_one,sum_add_distrib,
    sum_add_distrib,rev,eq,x] at w
  push_cast at w
  linarith! only [w,bound]


end Forward
open Forward

theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n G hf t ht
  obtain ⟨J,sub,r,lost⟩ := prune_triangles hf ht
  have free : (cycleGraph 6).Free J := fun e => hf (e.mono_right sub)
  obtain ⟨O,o,lim⟩ := orient free ht r
  have d := total free ht r o lim
  have b := cut free o
  have a : (1-1/(t:ℝ))*G.edgeFinset.card ≤ J.edgeFinset.card := by
    have h : t * G.edgeFinset.card ≤ G.edgeFinset.card + t * J.edgeFinset.card := by
      have e : G.edgeFinset.card ≤ G.edgeFinset.card-J.edgeFinset.card + J.edgeFinset.card := by omega
      have f := Nat.mul_le_mul_left t e
      rw [mul_add] at f
      exact f.trans (Nat.add_le_add_right lost _)
    have q : (t:ℝ)*G.edgeFinset.card ≤ G.edgeFinset.card + (t:ℝ)*J.edgeFinset.card := by exact_mod_cast h
    have p : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0<t)
    rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul,sub_le_comm]
    apply (le_div_iff₀ p).mpr
    linarith only [q]
  have x : (0:ℝ) ≤ t*n := by positivity
  linarith only [a,d,b,x,Nat.cast_nonneg (α:=ℝ) n]
