import OneYTruth.WeakTR.PortSinglePieces

/-! Splicing the ordinary words at the same price in both diagrams. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.SetTree (Obj mem num omega numbers V)
open OmegaY.PTO.Gap.SetTree.Build
open OmegaY.PTO.Gap.SetTree.Build.Relative (HC Unary)
namespace Inner
variable {N R O X Y Z : Type} {B : Structure N R O} {A : Numbers B}
set_option maxHeartbeats 650000

open OmegaY.PTO.Gap.SetTree (Term Expr pair elem node)
variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable [Nonempty N] [Nonempty R] [Nonempty O] (s : Source.Model true B)
  {p q l : X → Obj A} {a b d f i j x y z rₛ t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u' v' w' : X → R} {n oₛ : X → N}

namespace Play
variable {F G : N → Obj A} {H : X → Class₂ A}

variable {S : Obj A → Prop} {D L : Class₂ A}
open Spacing (IsOrd)

namespace Ports
variable {c e g k u v w Z₀ : Obj A}
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

namespace Segments
open Lengths Seal
open SetTree (IsFinite)
variable {m r m' r' e' i' j' k' a' b' c' d' f' g' : Obj A} {α β γ δ ε ζ : X → Obj A}

variable {h h' u' v' w' s₀ s₁ t₀ t₁ : Obj A}

variable {lib good scene top key out out' base : Obj A}

namespace Forest
variable {p₀ p₁ p₂ v₀ v₁ v₂ t₂ t₃ x' y' z' : Obj A}

variable {n₀ n₁ d₀ d₁ f₀' f₁' W₀ W₁ W₂ : Obj A}

variable {l₀ l₁ l₂ l₃ p₃ p₄ i₀ i₁ j₀ j₁ z₀ z₁ z₂ s₂ s₃ : Obj A}

namespace Packets
open Local.Diagram (slot slot_lt below_slot numeral_ord digit)
variable {m'₀ k₀ : ℕ} {U₀ U₁ U₂ : ℕ → Obj A}

open Spacing Prices
section
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}

variable (pay : OrdinaryCopy d p₀ f l₀ u x j c t a' g h d' p₂ W₀ l₂)
include pay




variable {t' : Obj A}
variable (rs₀ : RepSet h reds reds') (hs₀ : RepSet h homes homes') (ts₀ : Carried h tickets tickets')
    (sh : OrdinaryCopy e p₁ f' l₁ v x' j' c t' b' g' h' e' p₃ W₁ l₃)
    (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (cut : D x' x) (last₀ : D v u)
    (can : Ordinary l₀ u) (lift : LiftList b homes tickets u t t')
include sh dv

variable (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)


include cut last₀ rs can lift hs₀ ts₀ in
theorem OrdinaryCopy.plain_links :
    RowLinks (Twin D g' g) b homes' tickets' W₀ l₂ W₁ := by
  rintro a y i' w ⟨k,z',z,l,r,q⟩ v₀
  have sp := dv.audience.spine
  have win := sp.block sh.src.tree.ord cut last₀
  have n := (pay.map.coordinates r).1
  have m := (pay.map.coordinates r).2.1
  have d₀ := pay.map.origin s r
  have ord := (pay.ord_copy s d₀).mp v₀
  have p := fun i => pay.position s hs₀ ts₀ d₀ (b:=b) (i:=i) (j:=i')
  have into {j y} (a : Link f j z y) : mem y u :=
    pay.map.ord.1 _ m _ (dv.raw.prior _ _ _ a).2
  have open₀ {j y} (a : Link f j z y) : ∃ z₁, D z₁ y :=
    dv.audience.ordinary dv.raw (pay.old (into a)) (dv.raw.targets.target a)
  by_cases ok : k = zero A ∨ z ≠ x
  · have ok' : k = zero A ∨ z' ≠ x' := ok.imp_right (fun h eq => h (sp.single q (eq.symm ▸ cut)))
    have left := sh.mirror s l ok'
    have right := pay.mirror s r ok
    rw [left]
    constructor
    · rintro ⟨_,e,t⟩
      obtain ⟨_,_,u,p₀,r'⟩ := (dv.links q ord).mp e
      obtain ⟨_,a'⟩ := pay.map.full n (into u)
      exact ⟨_,_,(right _ _).mpr ⟨_,u,a'⟩,(p _).mpr p₀,Twin.copy s sh.map pay.map win r' t a'⟩
    rintro ⟨_,_,e,b,c⟩
    obtain ⟨_,u,t⟩ := (right _ _).mp e
    obtain ⟨_,h⟩ := open₀ u
    exact ⟨_,(dv.links q ord).mpr ⟨_,_,u,(p _).mp b,h⟩,
      Twin.reverse s sh.map pay.map win h t c ((sp.lt h last₀).mpr (into u))⟩
  have ne := fun a => ok (.inl a)
  have eq : z = x := Classical.byContradiction (fun h => ok (.inr h))
  subst z
  obtain rfl := sp.inj sh.src.tree.ord q cut
  have nk := (at_zero (n.ord pay.map.count)).resolve_left (Ne.symm ne)
  obtain ⟨m₀,y₀⟩ := pay.lst.2.2.1 _ ⟨nk,n⟩
  obtain ⟨m₁,y₁⟩ := sh.lst.2.2.1 _ ⟨nk,n⟩
  obtain ⟨_,t₀,ep⟩ := (lift _ _).mp y₁
  obtain rfl := pay.lst.2.2.2 t₀ y₀
  obtain ⟨k',lt⟩ := precedes (n.up (omega_ord A) pay.map.copies) nk
  have kn : Le k' c := .inl (n.down pay.map.count lt.1)
  have sc := (pay.lst.at_index y₀).2
  have right := pay.split s r nk lt y₀
  rw [sh.split s l nk lt y₁]
  constructor
  · rintro (⟨l₀,_,e,t⟩|⟨l₀,e⟩)
    · obtain ⟨_,_,b,u',p₀,r'⟩ := (dv.lower_part s rs last₀ can pay.hit pay.lst sc ep sh.src).mp ⟨l₀,e⟩
      obtain ⟨_,a'⟩ := pay.map.full kn (dv.raw.prior _ _ _ u').2
      exact ⟨_,_,(right _ _).mpr (.inl ⟨b,_,u',a'⟩),(p _).mpr p₀,
        Twin.copy s sh.map pay.map win r' t a'⟩
    obtain ⟨_,_,b,u',p₀,r'⟩ := (dv.upper_part s rs cut can pay.hit pay.lst sc ep sh.src).mp ⟨l₀,e⟩
    exact ⟨_,_,(right _ _).mpr (.inr ⟨b,u'⟩),(p _).mpr p₀,
      Twin.initial s sh.map pay.map win r' (sh.map.ord.1 _ sh.map.first _ (sh.src.prior _ _ _ e).2)⟩
  rintro ⟨_,_,e,b,c⟩
  rcases (right _ _).mp e with ⟨t,_,u',a'⟩|⟨t,u'⟩
  · obtain ⟨_,r'⟩ := dv.audience.ordinary dv.raw (pay.old (pay.src.prior _ _ _ u').2)
      (pay.src.targets.target u')
    obtain ⟨n₀,n₁⟩ := (dv.lower_part s rs last₀ can pay.hit pay.lst sc ep sh.src).mpr
      ⟨_,_,t,u',(p _).mp b,r'⟩
    exact .inl ⟨n₀,_,n₁,Twin.reverse s sh.map pay.map win r' a' c
      ((sp.lt r' last₀).mpr (dv.raw.prior _ _ _ u').2)⟩
  obtain ⟨_,r'⟩ := open₀ u'
  have y := Twin.reverse s sh.map pay.map win r' (pay.map.original s (into u')) c
    ((sp.lt r' last₀).mpr (into u'))
  obtain rfl := sh.map.single _ y (sh.map.original s ((sp.lt r' last₀).mpr (into u')))
  exact .inr ((dv.upper_part s rs cut can pay.hit pay.lst sc ep sh.src).mpr ⟨_,_,t,u',(p _).mp b,r'⟩)
end

section
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}

variable (pay : OrdinaryCopy d p₀ f l₀ u x j c t a' g h d' p₂ W₀ l₂)
include pay




variable {t' : Obj A}
variable (rs₀ : RepSet h reds reds') (hs₀ : RepSet h homes homes') (ts₀ : Carried h tickets tickets')
    (sh : OrdinaryCopy e p₁ f' l₁ v x' j' c t' b' g' h' e' p₃ W₁ l₃)
    (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (cut : D x' x) (last₀ : D v u)
    (can : Ordinary l₀ u) (lift : LiftList b homes tickets u t t')
include sh dv

variable (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)


include cut can lift rs in
theorem OrdinaryCopy.plain_tail (p : Image g k y r) (q : Image g' k z w)
    (c₀ : D z y) (ord : Ordinary l₀ y)
    (qw : lookup W₁ w w') (pr : lookup W₀ r r') (out : ¬mem y homes) : SameTail w' r' := by
  obtain ⟨_,a⟩ := pay.inp.all _ (pay.map.coordinates p).2.1
  obtain ⟨_,d⟩ := sh.inp.all _ (sh.map.coordinates q).2.1
  have tail := (dv.letters c₀ ord d a).2.2 out
  have sp := dv.audience.spine
  rcases pay.column s p pr a with ⟨h₀,l⟩|⟨rfl,n,_,_,_,_,_,_,_,b₀,u₀,_,_,e₀,_,le₀,z₀,t₀⟩
  · have ne : k = zero A ∨ z ≠ x' :=
      h₀.imp_right (fun h eq => h (sp.single c₀ (eq.symm ▸ cut)))
    have y := (sh.column s q qw d).resolve_right (fun h => ne.elim
      (fun e => SetTree.irrefl _ (e ▸ h.2.1)) (fun a => a h.1))
    exact ((SameTail.forward y.2).trans tail).trans (SameTail.moved l)
  obtain rfl := sp.inj sh.src.tree.ord c₀ cut
  obtain ⟨_,_,_,_,_,_,_,_,_,b₁,u₁,_,_,e₁,_,_,z₁,_⟩ :=
    (sh.column s q qw d).resolve_left (fun a => SetTree.irrefl _
      ((a.1.resolve_right (fun n => n rfl)) ▸ n))
  obtain ⟨_,b₂,m₀⟩ := (lift _ _).mp b₁
  obtain rfl := pay.lst.2.2.2 b₂ b₀
  obtain rfl := (Endpoint.away out).mp (dv.bill.plain_border s dv.raw dv.rows rs.coords pay.hit
    pay.lst can (pay.lst.at_index b₀).2 m₀)
  have sz := ((dv.sizes c₀ ord).2.2 out).2 _ ⟨_,a,u₀⟩
  obtain rfl := sz.unique sh.src.words ⟨_,d,u₁⟩
  exact tail.real_prefix e₀ u₁ u₀ le₀ z₁ z₀ t₀
end

section
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}

variable (pay : OrdinaryCopy d p₀ f l₀ u x j c t a' g h d' p₂ W₀ l₂)
include pay

variable {t' : Obj A}
variable (rs₀ : RepSet h reds reds') (hs₀ : RepSet h homes homes') (ts₀ : Carried h tickets tickets')
    (sh : OrdinaryCopy e p₁ f' l₁ v x' j' c t' b' g' h' e' p₃ W₁ l₃)
    (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (cut : D x' x) (last₀ : D v u)
    (can : Ordinary l₀ u) (lift : LiftList b homes tickets u t t')
include sh dv

variable (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)


include rs₀ hs₀ ts₀
include can cut lift rs in
theorem OrdinaryCopy.plain_letters :
    RowLetters (Twin D g' g) b bound homes' reds' tickets' W₀ l₂ W₁ := by
  rintro w r w' r' ⟨k,z,y,q,p,c₀⟩ ord qw pr
  have o := (pay.ordinary s p).mp ord
  obtain ⟨_,a₀⟩ := pay.inp.all _ (pay.map.coordinates p).2.1
  obtain ⟨_,d⟩ := sh.inp.all _ (sh.map.coordinates q).2.1
  have orig := pay.map.origin s p
  obtain ⟨l,h,_⟩ := dv.letters c₀ o d a₀
  simp_rw [hs₀.at_image s pay.map orig,rs₀.at_image s pay.map orig,
    pay.sizes s orig,ts₀.coord orig]
  refine ⟨?_,?_,pay.plain_tail s sh dv cut can lift rs p q c₀ o qw pr⟩
  · intro hy i g low out pos
    obtain ⟨t,v⟩ := pay.letter s p pr a₀ pos out.ne
    refine sh.outside s q qw d out (l hy _ _ low out t) ?_
    intro m eq n a
    have e := dv.audience.spine.single c₀ (eq.symm ▸ cut)
    obtain ⟨_,b₀,y₀⟩ := (lift _ _).mp a
    have r₀ := v _ e n b₀
    rwa [(Endpoint.fixed rs.coords.base (.inl (low.down rs.coords.base r₀))).mp y₀]
  intro red a e sz t i m
  refine sh.outside s q qw d (.inr (.inl rfl)) (h red a e sz t i m) ?_
  intro m' eq n aa
  have e₀ := dv.audience.spine.single c₀ (eq.symm ▸ cut)
  subst y
  obtain ⟨_,b₀,y₀⟩ := (lift _ _).mp aa
  have root := dv.bill.plain_border s dv.raw dv.rows rs.coords pay.hit pay.lst can
    (pay.lst.at_index b₀).2 y₀
  have hx := dv.rows.1 _ red
  have le₀ := pay.inp.fits _ _ a₀ (pay.sizes_help sz a₀) _ (pay.lst.at_index b₀).2.1
  obtain ⟨_,sz',pos'⟩ := (pay.src.points _ (pay.old pay.map.first)).positive
  obtain rfl := sz'.unique pay.src.words sz
  have pl := SizeAt.place sz ⟨pos',.inr rfl⟩
  have r' : Le m' e := by
    rcases le₀ with l|rfl
    · exact .inl (root.strict s dv.raw dv.bill rs.coords rs.tickets pl (.inl ⟨hx,t⟩) l)
    exact .inr (root.single dv.bill rs.coords (.inl pl) (.inl ⟨hx,t⟩))
  exact r'.up (m.2.ord (rs.ord s)) m.1
end

section
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}

variable (pay : OrdinaryCopy d p₀ f l₀ u x j c t a' g h d' p₂ W₀ l₂)
include pay

variable {t' : Obj A}
variable (rs₀ : RepSet h reds reds') (hs₀ : RepSet h homes homes') (ts₀ : Carried h tickets tickets')
    (sh : OrdinaryCopy e p₁ f' l₁ v x' j' c t' b' g' h' e' p₃ W₁ l₃)
    (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (cut : D x' x) (last₀ : D v u)
    (can : Ordinary l₀ u) (lift : LiftList b homes tickets u t t')
include sh dv

variable (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)


include rs₀ hs₀ ts₀ can lift rs cut last₀

theorem OrdinaryCopy.plain_display (mrk : MarkedBy d l₀ T) (mrk' : MarkedBy d' l₂ T) :
    Display op cost k₀ (Twin D g' g) b bound Θ₀ cap
      d' p₂ W₀ l₂ homes' reds' tickets' e' p₃ W₁ l₃ :=
  ⟨pay.tgt,pay.localRows s rs₀ hs₀ dv.rows,
    pay.ticketRows s rs₀ hs₀ ts₀ dv.rows dv.bill dv.staff (dv.audience.not_asleep last₀)
      mrk mrk' rs.weights,
    pay.staff s rs₀ dv.staff (dv.audience.not_asleep last₀),sh.tgt.tables,
    pay.audience s rs₀ sh.map sh.ed sh.lab dv sh.src cut last₀,
    pay.plain_links s hs₀ ts₀ sh dv cut last₀ can lift rs,
    pay.sizes_view s rs₀ hs₀ ts₀ sh dv,
    pay.plain_letters s rs₀ hs₀ ts₀ sh dv cut can lift rs,
    pay.payload s rs₀ sh dv cut last₀⟩
end

#print axioms OrdinaryCopy.plain_display

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
