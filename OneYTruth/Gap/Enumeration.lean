import OneYTruth.Gap.Canonical
import OneYTruth.Gap.Image
import OneYTruth.Gap.Thin

/-!
# A head-coded bijection for every infinite old segment

Use first preimages under the HC surjection to inject the segment into
ω. Inside the head the least closed subset of the segment exists by
separation, with no power set. On its natural numbers use the original
surjection. Elsewhere use identity. Replacement gives the resulting
graph, not just an external correspondence between two countable sorts.
-/
namespace OmegaY.PTO.Gap.Thin.Enumeration
open OneY.PairPTO.ACA.Second Reduct Formula Function
variable {U : Type} {V : ℕ → U → U → Prop}
  {w b f : U} {σ : ℕ → U} {ζ : ℕ → U → Prop} {D : (U → Prop) → Prop}

def First (V : ℕ → U → U → Prop) (f i y : U) :=
  Graph.Entry V f i y ∧ ∀ j, Mem V j i → ¬Graph.Entry V f j y

def Closed (V : ℕ → U → U → Prop) (w b f s : U) :=
  ∀ y, Mem V y b → ((¬Mem V y w → Mem V y s) ∧
    (Mem V y s → ∀ i, First V f i y → Mem V i s))

def Reach (V : ℕ → U → U → Prop) (w b f y : U) :=
  ∀ s, Closed V w b f s → Mem V y s

def Match (V : ℕ → U → U → Prop) (w b f i y : U) :=
  (Reach V w b f i ∧ Graph.Entry V f i y) ∨ (¬Reach V w b f i ∧ y = i)

/-- Slots 6,7,8 store w,b,f. -/
def first : Formula := .and (Graph.entry 8 11 10)
  (.all 12 (.imp (bel 12 11) (.neg (Graph.entry 8 12 10))))
def closed : Formula := .all 10 (.imp (bel 10 7)
  (.and (.imp (.neg (bel 10 6)) (bel 10 9))
    (.imp (bel 10 9) (.all 11 (.imp first (bel 11 9))))))
def reach : Formula := .all 9 (.imp closed (bel 0 9))
def matching : Formula :=
  alt (.and reach (Graph.entry 8 0 5)) (.and (.neg reach) (.eq 5 0))

theorem first_matrix : Matrix false first :=
  .both (Pure.entry_matrix _ _ _) (Val.all_matrix _ (Val.imp_matrix
    (.mem _ _) (.neg (Pure.entry_matrix _ _ _))))
theorem closed_matrix : Matrix false closed :=
  Val.all_matrix _ (Val.imp_matrix (.mem _ _)
    (.both (Val.imp_matrix (.neg (.mem _ _)) (.mem _ _))
      (Val.imp_matrix (.mem _ _) (Val.all_matrix _ (Val.imp_matrix first_matrix (.mem _ _))))))
theorem reach_matrix : Matrix false reach :=
  Val.all_matrix _ (Val.imp_matrix closed_matrix (.mem _ _))
theorem matching_matrix : Matrix false matching :=
  Val.alt_matrix (.both reach_matrix (Pure.entry_matrix _ _ _)) (.both (.neg reach_matrix) (.eq _ _))

theorem matching_slots (i) (h : matching.free false i) : i = 0 ∨ i = 5 ∨ 6 ≤ i := by
  have a := Pure.entry_slots 8 0 5 i
  have c := Pure.entry_slots 8 11 10 i
  have d := Pure.entry_slots 8 12 10 i
  simp only [matching,reach,closed,first,alt,Formula.all,Formula.imp,bel,free,true_and,forall_const] at h
  grind only

theorem reach_real :
    reach.Real V D σ ζ ↔ Reach V (σ 6) (σ 7) (σ 8) (σ 0) := by
  simp (disch := decide) only [reach,Reach,closed,Closed,first,First,real_all,
    real_imp,Real,Graph.entry_real,bel,Mem,update_self,update_of_ne]

def env (w b f : U) := update (update (fun _ : ℕ => w) 7 b) 8 f

theorem matching_real (x y : U) :
    matching.Real V D (update (update (env w b f) 0 x) 5 y) ζ ↔ Match V w b f x y := by
  simp (disch := decide) only [matching,Match,env,real_alt,Real,reach_real,
    Graph.entry_real,update_self,update_of_ne]

theorem earliest (M : Head.Model V) (sur : Graph.Surj V f w b)
    (trans : Head.Trans V w) (y : U) (hy : Mem V y b) :
    ∃ i, First V f i y := by
  obtain ⟨i,hit⟩ := (sur.2 y).mp hy
  have fresh : ¬ (Graph.entry 8 0 7).free false 2 := by
    intro h
    have e := Pure.entry_slots 8 0 7 2 h
    omega
  obtain ⟨s,a⟩ := M.separate _ (Pure.entry_matrix _ _ _) fresh (env w y f) (fun _ _ => False)
  simp (disch := decide) only [env,Graph.entry_real,update_of_ne,update_self] at a
  have reg := M.regular (fun _ => s) (fun _ _ => False) (fun _ => trivial)
  simp (disch := decide) only [regAx,real_imp,real_all,Real,update_self,update_of_ne] at reg
  obtain ⟨j,m,l⟩ := reg ⟨i,(a i).mpr ⟨sur.1.domain hit,hit⟩⟩
  have t := (a j).mp m
  exact ⟨j,t.2,fun u hu q => l u hu ((a u).mpr ⟨trans _ t.1 _ hu,q⟩)⟩


variable (M : Head.Model V) (sur : Graph.Surj V f w b) (inc : ∀ i, Mem V i w → Mem V i b)
  (trans : Head.Trans V w)
  (cmp : ∀ i j, Mem V i w → Mem V j w → Mem V i j ∨ i = j ∨ Mem V j i)

include M sur inc in
theorem previous {i : U} (m : Mem V i w) (h : Reach V w b f i) :
    ∃ y, Mem V y b ∧ Reach V w b f y ∧ First V f i y := by
  by_contra missing
  let σ := update (update (env w b f) 1 b) 5 i
  let p := reach.and (.neg (.eq 0 5))
  have small : Matrix false p := .both reach_matrix (.neg (.eq _ _))
  have fresh : ¬p.free false 2 := by
    intro t
    rcases t with t|t
    · have l := matching_slots 2 (.inl (.inl t))
      omega
    · simp [free] at t
  obtain ⟨s,hs⟩ := M.separate _ small fresh σ (fun _ _ => False)
  simp (disch := decide) only [p,σ,env,Real,reach_real,update_self,update_of_ne] at hs
  have cl : Closed V w b f s := by
    intro x mx
    constructor
    · intro out
      exact (hs _).mpr ⟨mx,fun z c => (c x mx).1 out,fun e => out (e.symm ▸ m)⟩
    · intro old j l
      have ok := ((hs _).mp old).2.1
      apply (hs _).mpr
      refine ⟨inc j (sur.1.domain l.1),fun z c => (c _ mx).2 (ok z c) _ l,?_⟩
      intro eq
      subst j
      exact missing ⟨x,mx,ok,l⟩
  exact ((hs _).mp (h s cl)).2.2 rfl

include M sur inc trans cmp in
theorem bijective :
    ∃ g, Graph.Surj V g w b ∧ ∀ i j y, Graph.Entry V g i y → Graph.Entry V g j y → i = j := by
  have closedR (y) (m : Mem V y b) (h : Reach V w b f y) (i) (a : First V f i y) :
      Reach V w b f i := fun s cl => (cl _ m).2 (h s cl) _ a
  have total (i) (m : Mem V i w) : ∃ y, ∀ z, Match V w b f i z ↔ z = y := by
    by_cases h : Reach V w b f i
    · obtain ⟨y,e,l⟩ := sur.1.2 i m
      exact ⟨y,fun z => ⟨fun p => p.elim (fun q => l z q.2) (fun q => (q.1 h).elim),
        fun t => .inl ⟨h,t.symm ▸ e⟩⟩⟩
    · exact ⟨i,fun z => ⟨fun p => p.elim (fun q => (h q.1).elim) And.right,
        fun t => .inr ⟨h,t⟩⟩⟩
  obtain ⟨g,d,eq⟩ := Image.graph M matching matching_matrix matching_slots
    (env w b f) w (Match V w b f) (fun _ _ => matching_real _ _) total
  have split (i y) (e : Graph.Entry V g i y) :
      (Reach V w b f y ∧ First V f i y) ∨ (¬Reach V w b f y ∧ y = i) := by
    obtain ⟨m,h⟩ := (eq _ _).mp e
    rcases h with ⟨r,t⟩|⟨r,rfl⟩
    · obtain ⟨z,_,u,a⟩ := previous M sur inc m r
      obtain rfl := sur.1.single t a.1
      exact .inl ⟨u,a⟩
    · exact .inr ⟨r,rfl⟩
  refine ⟨g,⟨d,fun y => ⟨?_,?_⟩⟩,?_⟩
  · intro m
    by_cases h : Reach V w b f y
    · obtain ⟨i,e⟩ := earliest M sur trans y m
      exact ⟨i,(eq _ _).mpr ⟨sur.1.domain e.1,.inl ⟨closedR y m h i e,e.1⟩⟩⟩
    · have t : Mem V y w := Classical.byContradiction fun n =>
        h (fun s c => (c y m).1 n)
      exact ⟨y,(eq _ _).mpr ⟨t,.inr ⟨h,rfl⟩⟩⟩
  · rintro ⟨i,e⟩
    rcases split i y e with ⟨_,u⟩|⟨_,rfl⟩
    · exact sur.range u.1
    · exact inc _ (d.domain e)
  · intro i j y x z
    rcases split i y x with ⟨h,l⟩|⟨h,rfl⟩ <;> rcases split j _ z with ⟨u,r⟩|⟨u,r⟩
    · rcases cmp i j (d.domain x) (d.domain z) with a|a|a
      · exact (r.2 i a l.1).elim
      · exact a
      · exact (l.2 j a r.1).elim
    · exact (u h).elim
    · exact (h u).elim
    · exact r


open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable (H : HeadData V)

theorem head_bijection (hc : Graph.HC (part V)) {E : Axis H}
    (lo : γ H < E) (hi : E < a H) :
    ∃ (g : Old V) (d : Num V ≃ Set.Iic E), ∀ (i : Num V) z, z < a H →
      (Graph.Entry V g.val i.val (Axis.val z) ↔ (d i).val = z) := by
  let w : Old V := ⟨H.omega,H.shared⟩
  let y : Old V := ⟨E.val,((H.ordinals _).mp hi).1⟩
  obtain ⟨s,h⟩ := successor H y
  have old (z : Axis H) (b : z < a H) : V 9 z.val z.val :=
    ((H.ordinals _).mp b).1
  have eq (z : Axis H) (b : z < a H) :
      Mem (part V) ⟨z.val,old z b⟩ s ↔ z ≤ E := by
    rw [h]
    exact (or_congr (show Mem (part V) ⟨z.val,old z b⟩ y ↔ z < E from Iff.rfl)
      (show (⟨z.val,old z b⟩ : Old V) = y ↔ z = E from
        Subtype.val_inj.symm.trans Axis.injective.eq_iff)).trans le_iff_lt_or_eq.symm
  have sub (i : Old V) (m : Mem (part V) i w) : Mem (part V) i s :=
    (h _).mpr (.inl (E.ord.1 _ lo _ m))
  have comp (i j : Old V) (m : Mem (part V) i w) (n : Mem (part V) j w) :
      Mem (part V) i j ∨ i = j ∨ Mem (part V) j i := by
    by_cases p : Mem (part V) i j
    · exact .inl p
    by_cases q : Mem (part V) j i
    · exact .inr (.inr q)
    exact .inr (.inl (Subtype.ext (trichotomy H
      (H.height_ord.1 _ (omega_below H) _ m) (H.height_ord.1 _ (omega_below H) _ n) p q)))
  obtain ⟨f,onto⟩ := hc w ((H.nameOmega _).mpr rfl) s ⟨y,(h _).mpr (.inr rfl)⟩
  obtain ⟨g,G,J⟩ := bijective H.model onto sub
    (fun _ b _ l => omega_sub H _ b _ l) comp
  let num (i : Num V) : Old V := ⟨i.val,H.num_old i⟩
  have total (i : Num V) : ∃ z : Set.Iic E, Graph.Entry (part V) g (num i)
      ⟨z.val.val,old _ (z.property.trans_lt hi)⟩ := by
    obtain ⟨u,k,_⟩ := G.1.2 (num i) ((H.numbers _).mp i.property)
    rcases (h u).mp (G.range k) with p|p
    · let z : Axis H := (⟨u.val,.inl (H.height_ord.1 _ hi _ p)⟩ :
        {z : U // Mem V z H.height ∨ z = H.height})
      exact ⟨⟨z,(show z < E from p).le⟩,k⟩
    · subst u
      exact ⟨⟨E,show E ≤ E from le_rfl⟩,k⟩
  choose d hd using total
  have unique : Injective d := by
    intro i j l
    have m := hd i
    rw [l] at m
    exact Subtype.ext (congrArg (fun x : Old V => x.val) (J _ _ _ m (hd j)))
  have surjective : Surjective d := by
    intro z
    obtain ⟨u,l⟩ := (G.2 _).mp ((eq z.val (z.property.trans_lt hi)).mpr z.property)
    let i : Num V := ⟨u.val,(H.numbers _).mpr (G.1.domain l)⟩
    exact ⟨i,Subtype.ext (Axis.injective (congrArg (fun x : Old V => x.val) (G.1.single (hd i) l)))⟩
  refine ⟨g,Equiv.ofBijective d ⟨unique,surjective⟩,fun i z b => ?_⟩
  have lift := (Image.entry_part H g (num i) _).mp (hd i)
  change Graph.Entry V g.val i.val z.val ↔ (d i).val = z
  exact ⟨fun t => Axis.injective (((Image.onDomain_part H g w).mp G.1).single lift t),
    fun e => e ▸ lift⟩

#print axioms previous
#print axioms bijective
#print axioms head_bijection

end OmegaY.PTO.Gap.Thin.Enumeration
