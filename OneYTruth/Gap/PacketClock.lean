import OneYTruth.Gap.PacketCompare

/-! The starts from the actual clock graph are strictly increasing
nonzero limits above the head. -/
namespace OmegaY.PTO.Gap.Thin.PacketTower
open Reduct BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop}
  {a b c d x y z s l i j f g t : U} {H : HeadData V}

def Open (V : ℕ → U → U → Prop) (a : U) :=
  ∀ i, Mem V i a → ∃ j, Mem V i j ∧ Mem V j a

theorem omega_open (H : HeadData V) : Open V H.omega := by
  intro i m
  obtain ⟨j,t,q⟩ := H.least.1.2 _ m
  exact ⟨j,(q _).mpr (.inr rfl),t⟩

theorem prod_open (h : Index.Times V a b c) (o : Open V a) : Open V c := by
  obtain ⟨A⟩ := chart h
  intro k m
  obtain ⟨i,j,p⟩ := A.onto _ m
  obtain ⟨mi,mj⟩ := (A.clean.typed p).1
  obtain ⟨u,l,r⟩ := o _ mj
  obtain ⟨v,t⟩ := A.total i u ⟨mi,r⟩
  exact ⟨v,(A.cmp _ _ _ p _ _ _ t).2.mpr (.inr ⟨rfl,l⟩),(A.clean.typed t).2⟩

theorem sum_open (h : Index.Plus V a b c) (oa : Open V a) (ob : Open V b) : Open V c := by
  obtain ⟨A⟩ := chart h
  intro k m
  obtain ⟨i,j,p⟩ := A.onto _ m
  have up : ∃ u, Mem V j u ∧ Index.Point V false a b i u := by
    rcases (A.clean.typed p).1 with ⟨e,m⟩|⟨e,m⟩
    · obtain ⟨u,l,r⟩ := oa _ m
      exact ⟨u,l,.inl ⟨e,r⟩⟩
    obtain ⟨u,l,r⟩ := ob _ m
    exact ⟨u,l,.inr ⟨e,r⟩⟩
  obtain ⟨u,l,r⟩ := up
  obtain ⟨v,t⟩ := A.total i u r
  exact ⟨v,(A.cmp _ _ _ p _ _ _ t).2.mpr (.inr ⟨rfl,l⟩),(A.clean.typed t).2⟩

theorem column (H : HeadData V) {mul : Bool} (A : Chart V mul a b c)
    (ox : Head.Ord V x) (filter : ∀ j, Mem V j x → Index.Point V mul a b i j)
    (oy : Head.Ord V y) (lim : ∀ j, Mem V j x → ∀ v, Index.Row V A.graph i j v → Mem V v y) :
    Below V x y := by
  apply emb H ox oy (Index.Row V A.graph i)
    (row H A.graph (Term.const i) (ident.fst id) (Term.snd _ _))
  · intro j m
    obtain ⟨v,t⟩ := A.total _ _ (filter _ m)
    exact ⟨v,lim _ m _ t,t⟩
  · exact fun _ _ l _ _ _ f g => (A.cmp _ _ _ f _ _ _ g).2.mpr (.inr ⟨rfl,l⟩)

theorem sum_left (H : HeadData V) (op : Index.Plus V a b c) : Below V a c := by
  obtain ⟨A⟩ := chart op
  obtain ⟨i,_,e⟩ := zero H
  exact column H A op.1 (i:=i) (fun _ m => .inl ⟨e,m⟩) A.ord
    (fun _ _ _ r => (A.clean.typed r).2)

theorem sum_right (H : HeadData V) (op : Index.Plus V a b c) : Below V b c := by
  obtain ⟨A⟩ := chart op
  obtain ⟨i,e⟩ := one H
  exact column H A op.2.1 (i:=i) (fun _ m => .inr ⟨e,m⟩) A.ord
    (fun _ _ _ r => (A.clean.typed r).2)

theorem sum_pos (H : HeadData V) (op : Index.Plus V a b c) (m : Mem V x b) : Mem V a c := by
  obtain ⟨A⟩ := chart op
  obtain ⟨i,_,e⟩ := zero H
  obtain ⟨j,t⟩ := one H
  obtain ⟨z,q⟩ := A.total j x (.inr ⟨t,m⟩)
  have mz := (A.clean.typed q).2
  have oz := PairLex.member_ord A.ord mz
  have h := column H A op.1 (i:=i) (fun _ m => .inl ⟨e,m⟩) oz (fun _ _ _ r =>
    (A.cmp _ _ _ r _ _ _ q).2.mpr (.inl (zero_in_one H e t)))
  exact h.down H oz op.1.1 A.ord mz

theorem prod_right (H : HeadData V) (op : Index.Times V a b c) (m : Mem V x a) :
    Below V b c := by
  obtain ⟨A⟩ := chart op
  apply emb H op.2.1 A.ord (fun i j => Index.Row V A.graph i x j)
    (row H A.graph (ident.fst id) (Term.const x) (Term.snd _ _))
  · intro j l
    obtain ⟨v,t⟩ := A.total j x ⟨l,m⟩
    exact ⟨v,(A.clean.typed t).2,t⟩
  · exact fun _ _ l _ _ _ f g => (A.cmp _ _ _ f _ _ _ g).2.mpr (.inl l)

def Stage (H : HeadData V) (s i x : U) :=
  ∃ l, Index.Times V H.omega i l ∧ Index.Plus V s l x

theorem Stage.above (H : HeadData V) (sum : Index.Plus V H.height H.omega s)
    (k : Stage H s i x) : Mem V H.height x ∧ Below V i x := by
  obtain ⟨z,m,_⟩ := zero H
  obtain ⟨l,w,u⟩ := k
  exact ⟨sum_left H u _ (sum_pos H sum m),fun y t => sum_right H u _ (prod_right H w m y t)⟩

theorem Stage.increase (H : HeadData V) (p : Stage H s i x) (q : Stage H s j y)
    (l : Mem V i j) : Mem V x y := by
  obtain ⟨z,m,_⟩ := zero H
  obtain ⟨_,u,t⟩ := p
  obtain ⟨_,v,r⟩ := q
  exact plus_lt H t r (mul_lt H u v (fun _ h => h) m l)

theorem Stage.limit (H : HeadData V) (sum : Index.Plus V H.height H.omega s)
    (k : Stage H s i x) : Open V x := by
  obtain ⟨_,w,u⟩ := k
  have head : Open V H.height := by
    intro i m
    obtain ⟨j,b,c⟩ := Canonical.limit H _ m
    exact ⟨j,c,b⟩
  exact sum_open u (sum_open sum head (omega_open H)) (prod_open w (omega_open H))

#print axioms Stage.above
#print axioms Stage.increase
#print axioms Stage.limit
end OmegaY.PTO.Gap.Thin.PacketTower
