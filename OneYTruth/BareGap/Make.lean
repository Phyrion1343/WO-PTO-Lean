import OneYTruth.BareGap.Send

/-! Payment at a new top site. Its internal charges come from lower full links to the cut. -/
namespace OmegaY.PTO.Gap.Comp.Plane
open OmegaY.Keys Function OneY.PairPTO.Ribbon
variable {r N m L i j : ℕ}
open Aux
variable {D n k : ℕ}
namespace Kit

variable {T : Kit D r m} {w u z : T.State} {x y c : Dot (r+1) m}
  {f g : Dot (r+1) m → Dot (r+1) m}
  {p q : F 0 r 3} {v v' : Store 0 r 3 (Dot (r+1) m)}
  {d : Bool} {t t' : Tag 0 r 3 (Dot (r+1) m)} {M : Mode 0 r (Dot (r+1) m)}
  {l : Fin r} {a : Aux.Keys 0 (Dot (r+1) m)} {b : Input 0 r 3 (Dot (r+1) m)}
  {price : Grade r m}

theorem raised (a : Spawn w u f j n x) (h : T.Win u) : T.Win w :=
  by unfold Win; rw [a.eq]; exact Answer.raise h a.lt.le

theorem prior (a : Spawn w u f j n x) (ok : Ready w w.b v) :
    Ready u x (Store.map f v) := by
  intro s i
  have m := a.live le_rfl (fun z hz _ => a.after _ hz.mem) (ok s i)
  cases s <;> exact m

theorem physical (a : Spawn w u f j n x) (ok : Ready w w.b v)
    (md : M.present w w.b) (p : F 0 r 3) :
    T.Physical u x ((label M v p).map f) := by
  rw [← a.toEmbed.label md ok]
  have r := prior a ok
  have v' : (M.map f).present u x := by
    cases M with
    | outer => trivial
    | localAt i t =>
      exact ⟨fun z => ⟨a.ord _ (md.1 z).1 (md.1 z).2,a.after _ (World.ordinal (md.1 z).1).mem⟩,
        (a.ordered md.1).mpr md.2⟩
  cases p with
  | imp | all => exact ⟨v',r.prior _⟩
  | atom b =>
    cases b with
    | call z t y =>
      rw [label,evalAtom]
      split
      · next h => exact ⟨r.key t,h.1,fun j => r .set (y.real j),fun j => r .ord (y.ord j)⟩
      trivial
    | bot => trivial
    | mem i y => exact r .set y
    | _ => simp only [label,evalAtom,Tag.bit]; split <;> trivial

theorem register (p : T.Physical w x t) : T.Registered w t := by
  cases t with
  | query => exact (p.1 0).1
  | _ => trivial

def Powered (w : T.State) : Tag 0 r 3 (Dot (r+1) m) → Prop
  | .imp (.localAt l a) _ _ _ | .all (.localAt l a) _ _ _ _ => Armed w l (a 0) w.b
  | _ => True

theorem paid (s : Spawn w u f j n x) (e : cap D ≤ j) (size : level t ≤ D)
    (p : T.Physical u x t) (power : T.Powered u t) (en : T.Enabled u t) :
    (fee u d t).Paid (cap D+4) x u.b := by
  have lower (p : Grade r m) (l : p.Before (.top (j-1))) (a : ℕ) (eq : p = .top a) :
      p.Paid (cap D+4) x u.b := by
    subst p
    change a < j-1 at l
    exact ⟨l.trans s.edge.1,s.edge.2.less l.le⟩
  have lit : (Grade.lit (tick d)).Paid (cap D+4) x u.b := by
    have lt : tick d < 2 := by cases d <;> decide
    exact ⟨lt,(s.tall T.pos).less lt.le⟩
  have pin {i : Fin r} {a} (z : a ∈ u.ord) (b : a < x)
      (h : Armed u i a u.b) (k : Fin (span D+1)) (l : 3 ≤ k.val) :
      (Grade.pin i (u.slot a k)).Paid (cap D+4) x u.b := by
    have v := (World.ordinal s.new).whole _ z b
    have arm : Armed u i a x := fun k => (h k).before (s.edge.2.lower i.isLt) (v k).le (v k)
    exact arm.paid z l s.edge.2
  have t' := fee_bound u d size e
  have b (k) : 3 ≤ (index D k d).val := by change 3 ≤ min _ (span D); unfold span; omega
  cases t with
  | query i a =>
    apply pin (p.1 0).1 (p.1 0).2 en
    cases d <;> simp [gate,span] <;> omega
  | imp M | all M =>
    cases M with
    | outer => exact lower _ t' _ rfl
    | localAt i a => exact pin (p.1.1 0).1 (p.1.1 0).2 power _ (b _)
  | _ => exact lit

variable [WellFoundedLT (Dot (r+1) m)]

theorem create (pay : Budget w j (n+1)) (h : cap D ≤ j)
    (d : Bool) (t : Tag 0 r 3 (Dot (r+1) m)) (size : level t ≤ D)
    (live : ∀ u f x, Spawn w u f j n x → T.Physical u x (t.map f))
    (power : ∀ u f, Flow w u f (.top j) →
      T.Powered u (t.map f) ∧ (d = true → T.Enabled u (t.map f)))
    (body : ∀ u f, Flow w u f (.top j) → Budget u j n →
      T.Consume u (T.Holds u) d (t.map f))
    (next : ∀ u f, Flow w u f (.top j) → Budget u j n →
      T.Holds u d (t.map f) → T.Win u) : T.Win w := by
  have pos : 0 < j := by unfold cap at h; omega
  obtain ⟨u,f,x,a⟩ := spawn T.pos pos pay
  apply raised a
  apply next u f a.toFlow a.pay
  have p := live _ _ _ a
  have b := power u f a.toFlow
  have sz : level (t.map f) ≤ D := by rwa [level_map]
  refine ⟨sz,register p,b.2,fun m => ⟨_,World.ordinal a.new,p,paid a h sz p b.1 m,
    _,Same.atom _,good_iff.mpr ?_⟩⟩
  intro z g e
  rw [Tag.compose]
  obtain ⟨l,r⟩ := a.stored _ _ e
  exact body _ _ l r

end Kit

end OmegaY.PTO.Gap.Comp.Plane
