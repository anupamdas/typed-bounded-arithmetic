import MuPVLean
open MuPVLean

#print KProof
#print KAxiom
#check @NDPrv.existsE
#check @NDPrv.eqI
#check @NDPrv.eqE
#check @NDPrv.weak
#check @NDPrv.weakHyp
#check @NDPrv.fpMono
#check @NDPrv.erasedEq
#check @checkKAxiom
#check @kfmInstArgs
#check @kfmSubst0
#check @kfmEqErased
#check @fpJoin
#check @checkKArgs

def triple (q : KTm) : KTm := .add (.add q q) q
def _probe_end : True := 0
