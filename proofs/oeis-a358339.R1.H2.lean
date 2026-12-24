import OMAReductions.R_oeis_a358339_R1
import Mathlib

/-!
# Board orbits two plies from rook mate

OEIS A358339 lists the two-ply count (n−2)(2n−3). We prove it for
the registered positions with a lone black king versus king and rook,
modulo all eight board symmetries. Orient the mating edge along the
bottom and Black's forced move to the right. The three possible shapes
then have (n−3)(n−1), (n−2)² and n−1 choices.

The one-ply classification below is shared with the preceding host
step. Both arguments use the zero-ply classification in @mbilenko03's
registered reduction.

https://oeis.org/A358339
https://github.com/lefttosolve2/open-math-agents/pull/193858
https://github.com/lefttosolve2/open-math-agents/pull/256512
-/

/-! The first ply and the action of board symmetries on white moves. -/
namespace RookOne
open OMA.S_oeis_a358339 OMA.R_oeis_a358339_R1
abbrev Sq := ℤ × ℤ

theorem end_legal {n : ℕ} {p : Pos} {w r : Sq} (h : Legal n p)
    (m : WMove n p.wk p.wr p.bk w r) : Legal n ⟨w,r,p.bk,false⟩ := by
  obtain ⟨wk,wr,bk,kw,rb,kb,sep,_⟩ := h
  rcases m with ⟨rfl,on,_,a,b,c⟩ | ⟨rfl,on,a,b,_⟩
  · exact legal_btm on wr bk a rb b c
  · exact legal_btm wk on bk a.symm b kb sep

theorem one {n : ℕ} {p : Pos} : HasDTM n 1 p ↔ Legal n p ∧ p.wtm = true ∧
    ∃ w r, WMove n p.wk p.wr p.bk w r ∧ HasDTM n 0 ⟨w,r,p.bk,false⟩ := by
  constructor
  · rintro ⟨leg,m,_⟩
    change MateIn n 1 p at m
    cases turn : p.wtm with
    | false =>
      simp only [MateIn,turn,Bool.false_eq_true,ite_false] at m
      obtain ⟨b,mv,_⟩ := m.1
      exact False.elim ((m.2 b mv).2.1 trivial)
    | true =>
      change (if p.wtm then _ else _) at m
      rw [if_pos turn] at m
      obtain ⟨w,r,mv,mate⟩ := m
      exact ⟨leg,rfl,w,r,mv,(hasDTM_zero_iff _ _).mpr ⟨end_legal leg mv,mate⟩⟩
  · rintro ⟨leg,turn,w,r,mv,mate⟩
    refine ⟨leg,?_,?_⟩
    · change MateIn n 1 p
      simp only [MateIn,turn,ite_true]
      exact ⟨w,r,mv,((hasDTM_zero_iff _ _).mp mate).2⟩
    · intro j hj
      by_contra! no
      have z : j=0 := by omega
      subst j
      exact ((mateIn_zero_iff _ _).mp hj).1 turn

private theorem same_ray {q d e : Sq} {k l : ℕ}
    (hd : d∈dirs) (he : e∈dirs) (hk : 1≤k) (hl : 1≤l)
    (eq : (q.1+(k:ℤ)*d.1,q.2+(k:ℤ)*d.2)=(q.1+(l:ℤ)*e.1,q.2+(l:ℤ)*e.2)) :
    d=e ∧ k=l := by
  have directions {v : Sq} (h : v∈dirs) : v=(1,0) ∨ v=(-1,0) ∨ v=(0,1) ∨ v=(0,-1) := by
    simpa [dirs] using h
  rcases directions hd with rfl|rfl|rfl|rfl <;>
    rcases directions he with rfl|rfl|rfl|rfl <;>
    simp at eq ⊢ <;> omega

theorem two_blocks {w b q s : Sq} : Slide (fun x => x=w ∨ x=b) q s ↔
    Attacked w q s ∧ Attacked b q s := by
  constructor
  · rintro ⟨d,hd,k,hk,eq,gap⟩
    exact ⟨⟨d,hd,k,hk,eq,fun j h1 h2 h => gap j h1 h2 (Or.inl h)⟩,
      ⟨d,hd,k,hk,eq,fun j h1 h2 h => gap j h1 h2 (Or.inr h)⟩⟩
  · rintro ⟨⟨d,hd,k,hk,eq,g1⟩,⟨e,he,l,hl,eq',g2⟩⟩
    obtain ⟨rfl,rfl⟩ := same_ray hd he hk hl (eq.symm.trans eq')
    exact ⟨_,he,_,hl,eq',fun j a z => not_or.mpr ⟨g1 j a z,g2 j a z⟩⟩

theorem move_d4 (n : ℕ) (i : Fin 8) (wk wr bk w r : Sq) :
    WMove n wk wr bk w r ↔ WMove n (d4Apply n i wk) (d4Apply n i wr)
      (d4Apply n i bk) (d4Apply n i w) (d4Apply n i r) := by
  simp only [WMove,two_blocks,ne_eq,(d4_inj n i).eq_iff,onBoard_d4,←attacked_d4_iff]
  simp only [kadj_d4]

end RookOne

/-! The free choice of the rook's starting rank after normalizing the mating edge. -/
namespace RookOne
open OMA.S_oeis_a358339 OMA.R_oeis_a358339_R1
structure Bottom (n : ℕ) (q : Pos) : Prop where
  mate : HasDTM n 0 q
  rook : q.wr.2 = 0
  black : q.bk.2 = 0

def raised (q : Pos) (z : ℤ) : Pos := ⟨q.wk,(q.wr.1,z),q.bk,true⟩

theorem normalize {n : ℕ} {q : Pos} (mq : HasDTM n 0 q) :
    ∃ i : Fin 8, Bottom n (mapPos n i q) := by
  rcases mate_on_edge mq with ⟨rw',hb|hb⟩ | ⟨rw',hb|hb⟩
  · exact ⟨0,(hasDTM_zero_mapPos n 0 q).mp mq,by simpa [mapPos,d4Apply] using rw'.trans hb,by simpa [mapPos,d4Apply] using hb⟩
  · exact ⟨2,(hasDTM_zero_mapPos n 2 q).mp mq,by simp [mapPos,d4Apply,rw',hb],by simp [mapPos,d4Apply,hb]⟩
  · exact ⟨4,(hasDTM_zero_mapPos n 4 q).mp mq,by simpa [mapPos,d4Apply] using rw'.trans hb,by simpa [mapPos,d4Apply] using hb⟩
  · exact ⟨6,(hasDTM_zero_mapPos n 6 q).mp mq,by simp [mapPos,d4Apply,rw',hb],by simp [mapPos,d4Apply,hb]⟩

private theorem row_threat {wk wr bk : Sq} (row : wr.2=bk.2) (away : wk.2≠wr.2) (ne : wr≠bk) :
    Attacked wk wr bk := by
  have nx : wr.1≠bk.1 := fun h => ne (Prod.ext h row)
  rcases lt_or_gt_of_ne nx with lt|gt
  · exact attacked_row_right row lt fun _ _ _ h => by have e := congrArg Prod.snd h; exact away e
  · exact attacked_row_left row gt fun _ _ _ h => by have e := congrArg Prod.snd h; exact away e

theorem raised_mate {n : ℕ} {q : Pos} (hn : 3≤n) (bottom : Bottom n q)
    {z : ℤ} (lo : 0<z) (hi : z<n) : HasDTM n 1 (raised q z) := by
  obtain ⟨ky,near,far,_⟩ := bottom_shape hn bottom.mate bottom.rook bottom.black
  obtain ⟨qw,qr,qb,kw,_,kb,apart,_⟩ := bottom.mate.1
  have rb : q.wr.1≠q.bk.1 := by intro h; simp [h] at far
  have rk : q.wr.1≠q.wk.1 := by intro h; rw [h] at far; omega
  have qrx := ((onBoard_cast _ _).mp qr)
  have on : OnBoard n (q.wr.1,z) := (onBoard_cast _ _).mpr ⟨qrx.1,qrx.2.1,lo.le,hi⟩
  have wt : q.wtm=false := Bool.eq_false_iff.mpr (((mateIn_zero_iff _ _).mp bottom.mate.2.1).1)
  apply one.mpr
  refine ⟨⟨qw,on,qb,fun h => by have e := congrArg Prod.fst h; exact rk e.symm,fun h => by have e := congrArg Prod.fst h; exact rb e,
        kb,apart,fun _ => not_attacked_skew rb (by change z≠q.bk.2; rw [bottom.black]; omega)⟩,
      rfl,q.wk,q.wr,Or.inr ⟨rfl,qr,kw.symm,fun h => by have e := congrArg Prod.fst h; exact rb e,?_⟩,?_⟩
  · apply two_blocks.mpr
    have down : q.wr.2<z := bottom.rook ▸ lo
    exact ⟨attacked_col_down rfl down (fun _ _ _ h => by have e := congrArg Prod.fst h; exact rk e.symm),
      attacked_col_down rfl down (fun _ _ _ h => by have e := congrArg Prod.fst h; exact rb e.symm)⟩
  · have e : (⟨q.wk,q.wr,q.bk,false⟩ : Pos)=q := pos_ext rfl rfl rfl wt.symm
    exact e.symm ▸ bottom.mate

theorem origin {n : ℕ} {q p : Pos} (hn : 3≤n) (bot : Bottom n q)
    (leg : Legal n p) (turn : p.wtm=true) (bk : q.bk=p.bk)
    (mv : WMove n p.wk p.wr p.bk q.wk q.wr) :
    0<p.wr.2 ∧ p.wr.2<n ∧ p=raised q p.wr.2 := by
  obtain ⟨ky,_,_,_⟩ := bottom_shape hn bot.mate bot.rook bot.black
  obtain ⟨_,rr,_,_,rb,_,_,safe⟩ := leg
  have bounds := (onBoard_cast _ _).mp rr
  have black : p.bk.2=0 := bk ▸ bot.black
  rcases mv with ⟨hold,_,adj,_,_,_⟩ | ⟨hold,_,_,_,slide⟩
  · have ydiff := ((kadj_iff _ _).mp adj).2.2
    have zero : p.wr.2=0 := hold ▸ bot.rook
    exact False.elim <| safe turn (row_threat (zero.trans black.symm) (by rw [abs_le] at ydiff; omega) rb)
  · have pos : 0<p.wr.2 := by
      by_contra! h
      have zero : p.wr.2=0 := by omega
      apply safe turn
      apply row_threat (zero.trans black.symm) _ rb
      rw [←hold,ky,zero]; decide
    have col : p.wr.1=q.wr.1 := by
      rcases attacked_aligned (two_blocks.mp slide).1 with same|same
      · exact same
      · have := bot.rook; omega
    exact ⟨pos,bounds.2.2.2,pos_ext hold.symm (Prod.ext col rfl) bk.symm turn⟩

end RookOne

/-! Orbit invariance and recovery of the terminal position and starting rank. -/
namespace RookOne
open OMA.S_oeis_a358339 OMA.R_oeis_a358339_R1

theorem image_of_orbit {n : ℕ} {p q : Pos} (eq : orbit n p=orbit n q) :
    ∃ i : Fin 8, mapPos n i p=q := by
  have mem : q∈orbit n q := equivPos_refl n q
  rwa [←eq] at mem

theorem decompose {n : ℕ} {p : Pos} (hn : 3≤n) (p1 : HasDTM n 1 p) :
    ∃ (q : Pos) (z : ℤ), Bottom n q ∧ 0<z ∧ z<n ∧ orbit n p=orbit n (raised q z) := by
  obtain ⟨leg,turn,w,r,mv,mate⟩ := one.mp p1
  let q : Pos := ⟨w,r,p.bk,false⟩
  obtain ⟨i,bottom⟩ := normalize (q:=q) mate
  have eqbk : (mapPos n i q).bk=(mapPos n i p).bk := rfl
  have moved := (move_d4 n i _ _ _ _ _).mp mv
  obtain ⟨lo,hi,eq⟩ := origin hn bottom ((legal_d4 _ _ _).mp leg) turn eqbk moved
  exact ⟨_,_,bottom,lo,hi,by rw [←eq,orbit_mapPos]⟩
end RookOne

/-! A distance of two plies means Black has a move and every reply hands White a mate in one. -/
namespace RookTwo
open OMA.S_oeis_a358339 OMA.R_oeis_a358339_R1 RookOne
abbrev Sq := ℤ × ℤ

theorem symmetric (a b : Sq) : KAdj a b ↔ KAdj b a := by
  rw [kadj_iff,kadj_iff,abs_sub_comm a.1,abs_sub_comm a.2,ne_comm]

private theorem no_black_one {n : ℕ} {p : Pos} (turn : p.wtm=false) : ¬ MateIn n 1 p := by
  intro h
  simp only [MateIn,turn,Bool.false_eq_true,ite_false] at h
  obtain ⟨b,mv,_⟩ := h.1
  exact (h.2 b mv).2.1 trivial

private theorem after_black {n : ℕ} {p : Pos} {b : Sq} (leg : Legal n p)
    (m : BMove n p.wk p.wr p.bk b) (nc : b≠p.wr) : Legal n ⟨p.wk,p.wr,b,true⟩ := by
  obtain ⟨ow,orr,_,kw,_,_,_,_⟩ := leg
  obtain ⟨on,_,ne,apart,safe⟩ := m
  exact ⟨ow,orr,on,kw,nc.symm,ne.symm,fun h => apart ((symmetric _ _).mp h),
    fun _ => safe.resolve_left nc⟩

theorem two {n : ℕ} {p : Pos} : HasDTM n 2 p ↔ Legal n p ∧ p.wtm=false ∧
    (∃ b, BMove n p.wk p.wr p.bk b) ∧
    ∀ b, BMove n p.wk p.wr p.bk b → b≠p.wr ∧ HasDTM n 1 ⟨p.wk,p.wr,b,true⟩ := by
  constructor
  · rintro ⟨leg,m,_⟩
    change MateIn n 2 p at m
    cases turn : p.wtm with
    | true =>
      change (if p.wtm then _ else _) at m
      rw [if_pos turn] at m
      obtain ⟨w,r,_,bad⟩ := m
      exact False.elim (no_black_one (p:=⟨w,r,p.bk,false⟩) rfl bad)
    | false =>
      change (if p.wtm then _ else _) at m
      simp only [turn,Bool.false_eq_true,ite_false] at m
      obtain ⟨b,hb,_⟩ := m.1
      refine ⟨leg,rfl,⟨b,hb⟩,?_⟩
      intro u hu
      obtain ⟨nc,win⟩ := m.2 u hu
      refine ⟨nc,after_black leg hu nc,win,?_⟩
      intro j hj
      by_contra! h
      have : j=0 := by omega
      subst j
      exact ((mateIn_zero_iff _ _).mp hj).1 rfl
  · rintro ⟨leg,turn,⟨b,hb⟩,all⟩
    refine ⟨leg,?_,?_⟩
    · change MateIn n 2 p
      change (if p.wtm then _ else _)
      simp only [turn,Bool.false_eq_true,ite_false]
      exact ⟨⟨b,hb,(all b hb).1⟩,fun c hc => ⟨(all c hc).1,(all c hc).2.2.1⟩⟩
    · intro j hj
      by_contra! h
      have cases' : j=0 ∨ j=1 := by omega
      rcases cases' with rfl|rfl
      · exact ((mateIn_zero_iff _ _).mp hj).2.2 ⟨b,hb⟩
      · exact no_black_one turn hj

theorem one_map {n : ℕ} {p : Pos} (i : Fin 8) (h : HasDTM n 1 p) : HasDTM n 1 (mapPos n i p) := by
  obtain ⟨leg,turn,w,r,mv,win⟩ := one.mp h
  exact one.mpr ⟨(legal_d4 n i p).mp leg,turn,_,_,(move_d4 n i _ _ _ _ _).mp mv,
    (hasDTM_zero_mapPos n i _).mp win⟩

theorem two_map {n : ℕ} {p : Pos} (i : Fin 8) (h : HasDTM n 2 p) : HasDTM n 2 (mapPos n i p) := by
  obtain ⟨leg,turn,ex,all⟩ := two.mp h
  refine two.mpr ⟨(legal_d4 _ _ _).mp leg,turn,(exists_bmove_d4 _ _ _ _ _).mp ex,?_⟩
  intro c hc
  let j : Fin 8 := match i.val with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 5 | _ => 7
  have pre : BMove n p.wk p.wr p.bk (d4Apply n j c) := by
    have x := bmove_d4 n j _ _ _ _ hc
    change BMove n (d4Apply n j (d4Apply n i p.wk)) (d4Apply n j (d4Apply n i p.wr))
      (d4Apply n j (d4Apply n i p.bk)) _ at x
    have inv (s : Sq) : d4Apply n j (d4Apply n i s)=s := d4_inv_apply n i s
    rw [inv,inv,inv] at x
    exact x
  obtain ⟨nc,win⟩ := all _ pre
  have undo : d4Apply n i (d4Apply n j c)=c := by
    fin_cases i <;> apply Prod.ext <;> simp [j,d4Apply]
  refine ⟨fun e => nc ?_,?_⟩
  · change c=d4Apply n i p.wr at e
    rw [e]; exact d4_inv_apply _ _ _
  · have y := one_map i win
    change HasDTM n 1 ⟨_,_,d4Apply n i (d4Apply n j c),true⟩ at y
    rw [undo] at y
    exact y

theorem one_near {n : ℕ} {p : Pos} (hn : 3≤n) (hm : HasDTM n 1 p)
    (height : p.wk.2=2) (zero : p.bk.2=0) :
    |p.wk.1-p.bk.1|≤1 ∧ (p.wk.1=p.bk.1 ∨ p.bk.1=0 ∨ p.bk.1=(n:ℤ)-1) := by
  obtain ⟨q,z,b,_,_,eq⟩ := decompose hn hm
  obtain ⟨i,id⟩ := image_of_orbit eq.symm
  obtain ⟨ky,near,_,shape⟩ := bottom_shape hn b.mate b.rook b.black
  have kx := congrArg (fun x : Pos => x.wk.1) id
  have bx := congrArg (fun x : Pos => x.bk.1) id
  have k := congrArg (fun x : Pos => x.wk.2) id
  have g := congrArg (fun x : Pos => x.bk.2) id
  rw [abs_le] at near ⊢
  have byq := b.black
  fin_cases i <;> simp [mapPos,raised,d4Apply] at kx bx k g <;> omega
end RookTwo

/-! Three canonical families, oriented by the only legal move of the black king. -/
namespace RookTwo
open OMA.S_oeis_a358339 OMA.R_oeis_a358339_R1 RookOne

def pos (x u v z : ℤ) : Pos := ⟨(u,2),(v,z),(x-1,0),false⟩
structure Base (n : ℕ) (x u v z : ℤ) : Prop where
  xlo : 1≤x
  xhi : x<n
  vlo : 0≤v
  vhi : v<n
  zlo : 1≤z
  zhi : z<n
  far : 2≤|v-x|
  king : u=x ∨ x=(n:ℤ)-1 ∧ u=x-1

def Shape (n : ℕ) (x u v z : ℤ) : Prop :=
  (x=1 ∧ u=1 ∧ 3≤v ∧ v<n ∧ 1≤z ∧ z<n) ∨
  (2≤x ∧ x<n ∧ u=x ∧ v=x-2 ∧ 2≤z ∧ z<n) ∨
  (x=(n:ℤ)-1 ∧ u=x-1 ∧ v=x-2 ∧ 1≤z ∧ z<n)

theorem far_split {x v : ℤ} (f : 2≤|v-x|) : v≤x-2 ∨ x+2≤v := by
  by_cases l : v≤x
  · rw [abs_of_nonpos (by omega)] at f; omega
  · rw [abs_of_nonneg (by omega)] at f; omega

theorem base_of_shape {n : ℕ} {x u v z : ℤ} (hn : 3≤n) (h : Shape n x u v z) :
    Base n x u v z := by
  rcases h with ⟨rfl,rfl,a,b,c,d⟩ | ⟨a,b,rfl,rfl,c,d⟩ | ⟨rfl,rfl,rfl,c,d⟩
  · exact ⟨by decide,by omega,by omega,b,c,d,by rw [abs_of_nonneg (by omega)]; omega,Or.inl rfl⟩
  · exact ⟨by omega,b,by omega,by omega,by omega,d,by simp,Or.inl rfl⟩
  · exact ⟨by omega,by omega,by omega,by omega,c,d,by simp,Or.inr ⟨rfl,rfl⟩⟩

theorem forced {n : ℕ} {x u v z : ℤ} (hn : 3≤n) (b : Base n x u v z)
    (win : HasDTM n 2 (pos x u v z)) : Shape n x u v z := by
  obtain ⟨xl,xh,vl,vh,zl,zh,far,king⟩ := b
  have gap := far_split far
  have all := (two.mp win).2.2.2
  by_cases left : x=1
  · exact Or.inl ⟨left,by omega,by omega,vh,zl,zh⟩
  have xl2 : 2≤x := by omega
  have file : v=x-2 := by
    by_contra ne
    have mv : BMove n (u,2) (v,z) (x-1,0) (x-2,0) := by
      refine ⟨?_,?_,?_,?_,Or.inr (not_attacked_skew ne (by change z≠0; omega))⟩
      · simp [OnBoard]; omega
      · simp [KAdj,Prod.mk.injEq]
      · intro e; have := congrArg Prod.snd e; norm_num at this
      · simp [KAdj]
    have good := (all (x-2,0) mv).2
    obtain ⟨near,pin⟩ := one_near hn good rfl rfl
    change |u-(x-2)|≤1 at near
    change u=x-2 ∨ x-2=0 ∨ x-2=(n:ℤ)-1 at pin
    rw [abs_le] at near
    omega
  rcases king with k|⟨edge,k⟩
  · refine Or.inr (Or.inl ⟨xl2,xh,k,file,?_,zh⟩)
    by_contra! low
    have z1 : z=1 := by omega
    have cap : BMove n (u,2) (v,z) (x-1,0) (v,z) := by
      refine ⟨?_,?_,?_,?_,Or.inl rfl⟩
      · simp [OnBoard]; omega
      · simp [KAdj,Prod.mk.injEq,file,z1]
      · intro e; have := congrArg Prod.snd e; change z=2 at this; omega
      · simp [KAdj,k,file,abs_le]
    exact (all (v,z) cap).1 rfl
  · exact Or.inr (Or.inr ⟨edge,k,file,zl,zh⟩)

theorem unique_move {n : ℕ} {x u v z : ℤ} (s : Shape n x u v z) {c : Sq}
    (mv : BMove n (u,2) (v,z) (x-1,0) c) : c=(x,0) := by
  obtain ⟨on,adj,_,apart,rook⟩ := mv
  rw [onBoard_cast] at on
  rcases c with ⟨a,b⟩
  have adj' := (kadj_iff _ _).mp adj
  have dx : |x-1-a|≤1 := adj'.2.1
  have dy : |0-b|≤1 := adj'.2.2
  have change_sq : a≠x-1 ∨ b≠0 := by
    by_contra! e
    exact adj'.1 (Prod.ext e.1.symm e.2.symm)
  have outside : b≠1 ∨ a<u-1 ∨ u+1<a := by
    by_contra! e
    apply apart
    refine (kadj_iff _ _).mpr ⟨?_,abs_le.mpr ?_,abs_le.mpr ?_⟩
    · intro h
      have h' : b=2 := congrArg Prod.snd h
      omega
    · change -1≤a-u ∧ a-u≤1
      omega
    · change -1≤b-2 ∧ b-2≤1
      omega
  rw [abs_le] at dx dy
  have cut (same : a=v) (low : b<z) (clear : u≠v) : False := by
    rcases rook with cap|safe
    · have e := congrArg Prod.snd cap; change b=z at e; omega
    · apply safe
      exact attacked_col_down same.symm low (fun _ _ _ e => by have h := congrArg Prod.fst e; exact clear h)
  have unblocked : a≠v ∨ z≤b ∨ u=v := by
    by_contra! e
    exact cut e.1 e.2.1 e.2.2
  change 0≤a ∧ a<(n:ℤ) ∧ 0≤b ∧ b<(n:ℤ) at on
  apply Prod.ext <;> dsimp
  all_goals rcases s with h|h|h <;> omega

theorem forward_move {n : ℕ} {x u v z : ℤ} (b : Base n x u v z) (hn : 3≤n) :
    BMove n (u,2) (v,z) (x-1,0) (x,0) := by
  obtain ⟨xl,xh,vl,vh,zl,zh,far,king⟩ := b
  have gap := far_split far
  refine ⟨?_,?_,?_,?_,Or.inr (not_attacked_skew (by change v≠x; omega) (by change z≠0; omega))⟩
  · simp [OnBoard]; omega
  · simp [KAdj,Prod.mk.injEq]
  · intro e; have := congrArg Prod.snd e; norm_num at this
  · simp [KAdj]

theorem after {n : ℕ} {x u v z : ℤ} (hn : 3≤n) (b : Base n x u v z) :
    HasDTM n 1 ⟨(u,2),(v,z),(x,0),true⟩ := by
  obtain ⟨xl,xh,vl,vh,zl,zh,far,king⟩ := b
  let q : Pos := ⟨(u,2),(v,0),(x,0),false⟩
  have m : HasDTM n 0 q := by
    rcases king with rfl|⟨edge,off⟩
    · exact straight_bottom_hasDTM n hn _ _ (by omega) xh vl vh far
    · have g := far_split far
      have a := offset_left_hasDTM n hn ((n:ℤ)-1-v) (by omega) (by omega)
      have eq : mapPos n 1 ⟨(1,2),((n:ℤ)-1-v,0),(0,0),false⟩=q := by
        apply pos_ext <;> simp [q,mapPos,d4Apply,Prod.mk.injEq] <;> omega
      exact eq ▸ (hasDTM_zero_mapPos _ 1 _).mp a
  exact raised_mate hn (q:=q) ⟨m,rfl,rfl⟩ (by omega) zh

theorem wins {n : ℕ} {x u v z : ℤ} (hn : 3≤n) (s : Shape n x u v z) :
    HasDTM n 2 (pos x u v z) := by
  have b := base_of_shape hn s
  have mv := forward_move b hn
  refine two.mpr ⟨?_,rfl,⟨_,mv⟩,?_⟩
  · obtain ⟨xl,xh,vl,vh,zl,zh,far,king⟩ := b
    have gap := far_split far
    apply legal_btm
    · simp [OnBoard]; omega
    · simp [OnBoard]; omega
    · simp [OnBoard]; omega
    · simp [Prod.mk.injEq]; omega
    · simp [Prod.mk.injEq]; omega
    · simp [Prod.mk.injEq]
    · simp [KAdj]
  · intro c hc
    obtain rfl := unique_move s hc
    exact ⟨by intro e; have t := congrArg Prod.snd e; change 0=z at t; have := b.zlo; omega,after hn b⟩
end RookTwo

/-! Every two-ply orbit has exactly one representative in the three families. -/
namespace RookTwo
open OMA.S_oeis_a358339 OMA.R_oeis_a358339_R1 RookOne
def Rep (n : ℕ) (p : Pos) : Prop := ∃ x u v z, Shape n x u v z ∧ orbit n p=orbit n (pos x u v z)

private theorem rep_of_same {n : ℕ} {p q : Pos} (e : orbit n p=orbit n q) (r : Rep n q) : Rep n p := by
  obtain ⟨x,u,v,z,s,h⟩ := r
  exact ⟨x,u,v,z,s,e.trans h⟩

private theorem leftward {n : ℕ} {p q : Pos} {z : ℤ} (hn : 3≤n) (hp : HasDTM n 2 p)
    (b : Bottom n q) (lo : 0<z) (hi : z<n) (wk : p.wk=q.wk) (wr : p.wr=(q.wr.1,z))
    (by' : p.bk.2=0) (toward : p.bk.1=q.bk.1-1) : Rep n p := by
  obtain ⟨ky,_,far,shape⟩ := bottom_shape hn b.mate b.rook b.black
  have newb := (onBoard_cast _ _).mp b.mate.1.2.2.1
  have newr := (onBoard_cast _ _).mp b.mate.1.2.1
  have old := (onBoard_cast _ _).mp hp.1.2.2.1
  have xl : 1≤q.bk.1 := by omega
  have base : Base n q.bk.1 q.wk.1 q.wr.1 z :=
    ⟨xl,newb.2.1,newr.1,newr.2.1,by omega,hi,far,by omega⟩
  have eq : p=pos q.bk.1 q.wk.1 q.wr.1 z := pos_ext (wk.trans (Prod.ext rfl ky)) wr
    (Prod.ext toward by') (two.mp hp).2.1
  exact ⟨_,_,_,_,forced hn base (eq ▸ hp),congrArg _ eq⟩

theorem represented {n : ℕ} {p : Pos} (hn : 3≤n) (win : HasDTM n 2 p) : Rep n p := by
  obtain ⟨c,move⟩ := (two.mp win).2.2.1
  obtain ⟨q,z,b,lo,hi,eq⟩ := decompose hn (((two.mp win).2.2.2 c move).2)
  obtain ⟨i,rot⟩ := image_of_orbit eq
  let P := mapPos n i p
  have hp : HasDTM n 2 P := two_map i win
  have raw_wk := congrArg Pos.wk rot
  have w : P.wk=q.wk := raw_wk
  have raw_wr := congrArg Pos.wr rot
  have r : P.wr=(q.wr.1,z) := raw_wr
  have raw_bk := congrArg Pos.bk rot
  have c' : d4Apply n i c=q.bk := raw_bk
  have mv := bmove_d4 n i _ _ _ _ move
  rw [c'] at mv
  obtain ⟨ky,_,_,shape⟩ := bottom_shape hn b.mate b.rook b.black
  have old := (onBoard_cast _ _).mp hp.1.2.2.1
  have adj : KAdj P.bk q.bk := mv.2.1
  obtain ⟨ne,dx,dy⟩ := (kadj_iff _ _).mp adj
  have nk : ¬KAdj P.wk P.bk := hp.1.2.2.2.2.2.2.1
  have sep := hp.1.2.2.2.2.2.1
  rw [kadj_iff] at nk
  have y := b.black
  have wy : P.wk.2=q.wk.2 := congrArg Prod.snd w
  have wx : P.wk.1=q.wk.1 := congrArg Prod.fst w
  rw [abs_le] at dx dy
  have y0 : P.bk.2=0 := by
    by_contra bad
    apply nk
    exact ⟨sep,abs_le.mpr (by omega),abs_le.mpr (by omega)⟩
  have split : P.bk.1=q.bk.1-1 ∨ P.bk.1=q.bk.1+1 := by
    have nx : P.bk.1≠q.bk.1 := fun ex => ne (Prod.ext ex (y0.trans y.symm))
    omega
  apply rep_of_same (orbit_mapPos n i p).symm
  rcases split with left|right
  · exact leftward hn hp b lo hi w r y0 left
  · apply rep_of_same (orbit_mapPos n 1 P).symm
    let q' := mapPos n 1 q
    have b' : Bottom n q' := ⟨(hasDTM_zero_mapPos n 1 q).mp b.mate,b.rook,b.black⟩
    apply leftward hn (two_map 1 hp) b' lo hi
    · exact congrArg (d4Apply n 1) w
    · change d4Apply n 1 P.wr=_
      rw [r]; rfl
    · exact y0
    · change (n:ℤ)-1-P.bk.1=(n:ℤ)-1-q.bk.1-1
      omega

theorem canonical {n : ℕ} {x u v z x' u' v' z' : ℤ} (hn : 3≤n)
    (a : Shape n x u v z) (b : Shape n x' u' v' z')
    (eq : orbit n (pos x u v z)=orbit n (pos x' u' v' z')) :
    (x,u,v,z)=(x',u',v',z') := by
  obtain ⟨i,rot⟩ := image_of_orbit eq
  have step := forward_move (base_of_shape hn a) hn
  have mapped := bmove_d4 n i _ _ _ _ step
  change BMove n (mapPos n i (pos x u v z)).wk (mapPos n i (pos x u v z)).wr
    (mapPos n i (pos x u v z)).bk (d4Apply n i (x,0)) at mapped
  rw [rot] at mapped
  have dest : d4Apply n i (x,0)=(x',0) := unique_move b mapped
  have old : d4Apply n i (x-1,0)=(x'-1,0) := congrArg Pos.bk rot
  have id : i=0 := by fin_cases i <;> simp [d4Apply,Prod.mk.injEq] at dest old ⊢ <;> omega
  subst i
  rw [mapPos_zero] at rot
  have w := congrArg (fun q : Pos => q.wk.1) rot
  have r := congrArg Pos.wr rot
  have xx : x=x' := congrArg Prod.fst dest
  change (v,z)=(v',z') at r
  change u=u' at w
  exact Prod.ext xx (Prod.ext w r)

end RookTwo

/-! Counting the oriented representatives on the original quotient by board symmetries. -/
namespace RookTwo
open OMA.S_oeis_a358339 OMA.R_oeis_a358339_R1

abbrev Codes (n : ℕ) := (Fin (n-3) × Fin (n-1)) ⊕ ((Fin (n-2) × Fin (n-2)) ⊕ Fin (n-1))
abbrev Coord := ℤ × ℤ × ℤ × ℤ

def coords (n : ℕ) : Codes n → Coord
  | .inl (a,b) => (1,1,(a.val:ℤ)+3,(b.val:ℤ)+1)
  | .inr (.inl (a,b)) => ((a.val:ℤ)+2,(a.val:ℤ)+2,(a.val:ℤ),(b.val:ℤ)+2)
  | .inr (.inr b) => ((n:ℤ)-1,(n:ℤ)-2,(n:ℤ)-3,(b.val:ℤ)+1)

def board (c : Coord) := pos c.1 c.2.1 c.2.2.1 c.2.2.2
def valid (n : ℕ) (c : Coord) := Shape n c.1 c.2.1 c.2.2.1 c.2.2.2

theorem code_valid {n : ℕ} (hn : 3≤n) (t : Codes n) : valid n (coords n t) := by
  rcases t with ⟨a,b⟩ | ⟨a,b⟩ | b
  · have := a.isLt; have := b.isLt
    dsimp [coords,valid,Shape]; left; omega
  · have := a.isLt; have := b.isLt
    dsimp [coords,valid,Shape]; right; left; omega
  · have := b.isLt
    dsimp [coords,valid,Shape]; right; right; omega

theorem code_inj {n : ℕ} (hn : 3≤n) : Function.Injective (coords n) := by
  intro t s h
  rcases t with ⟨a,b⟩ | ⟨a,b⟩ | a <;> rcases s with ⟨c,d⟩ | ⟨c,d⟩ | c
  all_goals simp only [coords,Prod.mk.injEq] at h
  all_goals first | omega | simp only [Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,Fin.ext_iff]; omega

theorem code_exists {n : ℕ} (hn : 3≤n) {x u v z : ℤ} (s : Shape n x u v z) :
    ∃ t, coords n t=(x,u,v,z) := by
  rcases s with ⟨rfl,rfl,vl,vh,zl,zh⟩ | ⟨xl,xh,eu,ev,zl,zh⟩ | ⟨rfl,rfl,rfl,zl,zh⟩
  · refine ⟨.inl (⟨(v-3).toNat,by omega⟩,⟨(z-1).toNat,by omega⟩),?_⟩
    simp [coords,Prod.mk.injEq]; omega
  · subst u; subst v
    refine ⟨.inr (.inl (⟨(x-2).toNat,by omega⟩,⟨(z-2).toNat,by omega⟩)),?_⟩
    simp [coords,Prod.mk.injEq]; omega
  · refine ⟨.inr (.inr ⟨(z-1).toNat,by omega⟩),?_⟩
    simp [coords,Prod.mk.injEq]; omega

theorem exact_count (n : ℕ) (hn : 3≤n) : A n 2=(n-2)*(2*n-3) := by
  let Orbits := {o : Set Pos // ∃ p, HasDTM n 2 p ∧ o=orbit n p}
  let f (t : Codes n) : Orbits :=
    ⟨orbit n (board (coords n t)),_,wins hn (code_valid hn t),rfl⟩
  have inj : Function.Injective f := by
    intro a b e
    apply code_inj hn
    exact canonical hn (code_valid hn a) (code_valid hn b) (congrArg Subtype.val e)
  have sur : Function.Surjective f := by
    rintro ⟨o,p,hp,rfl⟩
    obtain ⟨x,u,v,z,s,e⟩ := represented hn hp
    obtain ⟨t,c⟩ := code_exists hn s
    refine ⟨t,Subtype.ext ?_⟩
    change orbit n (board (coords n t))=orbit n p
    rw [c]; exact e.symm
  have card := Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
  change Nat.card (Codes n)=A n 2 at card
  simp only [Codes,Nat.card_sum,Nat.card_prod,Nat.card_fin] at card
  obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
  rw [← card]
  have e : 2*(k+3)-3=2*k+3 := by omega
  rw [e]; simp; ring

theorem original : OMA.R_oeis_a358339_R1.H2 := by
  intro n hn _
  rw [exact_count n hn,exact_count (n+1) (by omega)]
  have a : n+1-2=n-2+1 := by omega
  have b : 2*(n+1)-3=(2*n-3)+2 := by omega
  rw [a,b]; nlinarith [show 0<2*n-3 by omega]

end RookTwo

theorem OMA.solution : OMA.R_oeis_a358339_R1.H2 := RookTwo.original
