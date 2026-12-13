import OAI.NumberTheory.EffectiveVojta.Problem

/-! Candidate input for P^1 over Q(i), t=X/Y.  This supplies the
finite syntactic payload, NOT the scheme-level Problem.Encoded proof. -/
namespace DOAMVojtaInput
open OAI.NumberTheory.EffectiveVojta

def Kcode : Coeff := [(1,1),(0,1),(1,1)]
def onePoly : Poly := [([],[(1,1)])]
def tPoly : Poly := [([0],[(1,1)])]
def affineLine : EqPatch := (1,[])
def projectiveCoordinates : Recipe := [(0,[],[],[tPoly,onePoly])]
def trivialCoordinates : Recipe := [(0,[],[],[onePoly])]
def heightCode : HeightCode := (projectiveCoordinates,trivialCoordinates)
def divisorPoly : Poly :=
  [([0,0,1],[(1,1)]),([0,1,1],[(1,1)])]
def contactCode : ContactCode := ([],true,[(projectiveCoordinates,[divisorPoly])])
def packet : Packet := (heightCode,heightCode,contactCode)
def input : Input := ((Kcode,[(affineLine,packet)]),(1,(1,6)))

end DOAMVojtaInput
